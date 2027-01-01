import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O51FiniteNSAndAsymPolarCycles

/-!
# O61 (`O-1` | `O44 × O51` upgrade):
# Stochastic & Deterministic Momentum Finite-`NS_k` Non-Convex `Muon` Convergence (`O(T^{-1/4})`)
# and Sharp `β = 0` Persistent-Bias Non-Convergence Counterexample

Closes the explicit open gap in `FRAMEWORK.md` **`O-1`** (*"open: momentum/stochastic finite-`NS_k`"*),
upgrading `O44.momentum_muon_stationarity_rate` (exact polar factor, deterministic) and
`O51.frobNormNS_cert_of_band` (finite-`NS_k` certificates, zero `σ_min` floor) to real-world
**EMA-momentum + Frobenius-normalized finite-step Newton–Schulz `NS_k` `Muon`** under both
deterministic and stochastic conditionally-unbiased gradient oracles:

1. **Weighted Finite-Product Expectation & Causality API (`prodProb`, `expProd`,
   `expProd_sq_le_sq`, `expProd_cond_eq_zero`, `expProd_cond_le`)**:
   Exact product probability law on `Fin T → Ω` for any finite outcome space `(Ω, p)` via the
   swap involution `(ω, j) ↦ (Function.update ω t j, ω t)`.

2. **Matrix Frobenius & `1×1` Sign Helpers (`frobInner_le_frobNorm_mul`,
   `frobNormSq_add_le_convex`, `frobNormNS_one_by_one`)**:
   Cleanly isolates exact odd-polynomial sign action of `O51.frobNormNS` on `1×1` matrices
   (covering `nsCubic`, `nsFlat5`, and Keller Jordan's `nsJordan` simultaneously for all `k : ℕ`).

3. **Deterministic Momentum Finite-`NS_k` Non-Convex Convergence
   (`detMomNS_stationarity_rate`, `detMomNS_sqrtT_rate`)**:
   For ALL `m, n, k : ℕ`, `T ≥ 1`, `0 ≤ β < 1`, `η > 0`, arbitrary `W₀, M₀`, ANY band
   `α s ≤ φ_k(s) ≤ γ` on `[0, 1]` (`α > 0, γ ≥ 0`), spectral descent smoothness `L_s ≥ 0`,
   and Frobenius gradient Lipschitz `L_F ≥ 0`, proves exact non-asymptotic bounds on both
   `(1/T) ∑ ‖M_{t+1}‖_F` and `(1/T) ∑ ‖G_t‖_F` with zero `σ_min` floor and zero exact-polar
   assumption, plus an explicit `O(1/√T)` tuned corollary at `η = 1/√T`.

4. **Stochastic Momentum Finite-`NS_k` Non-Convex Convergence
   (`stochMomNS_stationarity_rate`, `stochMomNS_tuned_rate`, `stochMomNS_cubic_tuned_rate`,
   `stochMomNS_jordan_tuned_rate`, `stochMomNS_of_frobSmooth_tuned_rate`)**:
   Under ANY conditionally-unbiased variance-`σ²` noise oracle `ξ t W ω` (allowing state-dependent
   mini-batch noise!), tracks `D_t = M_{t+1} - G_t` via exact zero-cross-term recursion
   `𝔼[‖D_{t+1}‖_F²] ≤ β 𝔼[‖D_t‖_F²] + (β² / (1 - β)) L_F² γ² r η² + (1 - β)² σ²`, yielding the
   sharp single-loop **`O(T^{-1/4})`** expected-stationarity rate at `β = 1 - T^{-1/2}`,
   `η = T^{-3/4}` (instantiated unconditionally for `nsCubic` and Keller Jordan `nsJordan`, all
   `m, n, k : ℕ`, all `T ≥ 1`).

5. **Sharp `β = 0` Stochastic Non-Convergence Counterexample
   (`zeroMom_ns_lyapunov_bound`, `zeroMom_ns_persistent_bias`)**:
   On the globally `1`-smooth, strictly convex `1×1` quadratic `f(W) = (1/2) ‖W‖_F²` (`G(W) = W`,
   `W₀ = 0`, `f_* = 0`) with asymmetric zero-mean variance-`3` noise `p = ![3/4, 1/4]`,
   `ξ = ![1, -3]`, proves via the exponential Lyapunov function `V(x) = 2^{(x + 1)/η_e}` that
   `β = 0` (`frobNormNS` with ANY odd polynomial satisfying `c_k = φ_k(1) > 0`, ANY `k : ℕ`, ANY
   `0 < η_e = c_k η ≤ 1/16`, and ALL `t ≥ 8/η_e`) suffers persistent bias:
   `𝔼[‖G_t‖_F] ≥ 7/16` and `𝔼[f(W_t)] ≥ 7/64` forever — never converging even as `η → 0⁺`!

6. **Concrete Witnesses (`o61_momentum_vs_zeroMom_separation_witness`, `o61_det_2x2_jordan_witness`)**:
   - Same problem (`f(W) = (1/2) ‖W‖_F²`, `W₀ = M₀ = 0`, `p = ![3/4, 1/4]`, `ξ = ![1, -3]`):
     - Cubic `NS_k` (all `k : ℕ`, `T = 2^20`, `η = 2^{-15}`): `β = 1 - 2^{-10}` gives avg `≤ 3/16`,
       while `β = 0` gives avg `≥ 21/64 > 3/16`!
     - Keller Jordan `NS_5` (`T = 2^24`, `η = 2^{-18}`): `β = 1 - 2^{-12}` gives avg `≤ 5/32`,
       while `β = 0` gives avg `≥ 21/64 > 5/32`!
   - Non-commuting `2×2` SPD quadratic `f(W) = (1/2) ‖W A^{1/2}‖_F²` (`A = diag(4, 1)`,
     `W₀ = [[1, 1], [0, 1]]`, `[W₀, A] ≠ 0`, `M₀ = 0`, `β = 1/2`, Jordan `NS_5`) concrete
     `O(1/√T)` instantiation.
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O44Muon
open TheoryLab.NNSubRiemannian.O51FiniteNS

namespace TheoryLab.NNSubRiemannian.O61MomFiniteNS

/-! ### 1. Weighted Finite-Product Expectation & Causality Helpers -/

/-- Product probability mass on `Fin T → Ω` for weights `p : Ω → ℝ`. -/
def prodProb {Ω : Type*} [Fintype Ω] {T : ℕ} (p : Ω → ℝ) (ω : Fin T → Ω) : ℝ :=
  ∏ t : Fin T, p (ω t)

/-- Expectation with respect to the product law `prodProb p` on `Fin T → Ω`. -/
def expProd {Ω : Type*} [Fintype Ω] {T : ℕ} (p : Ω → ℝ) (F : (Fin T → Ω) → ℝ) : ℝ :=
  ∑ ω : Fin T → Ω, prodProb p ω * F ω

lemma prodProb_nonneg {Ω : Type*} [Fintype Ω] {T : ℕ} {p : Ω → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (ω : Fin T → Ω) : 0 ≤ prodProb p ω :=
  Finset.prod_nonneg fun t _ => hp0 (ω t)

lemma sum_prodProb_eq_one {Ω : Type*} [Fintype Ω] {T : ℕ} {p : Ω → ℝ}
    (hp1 : ∑ j : Ω, p j = 1) : ∑ ω : Fin T → Ω, prodProb p ω = 1 := by
  have h : (∏ _t : Fin T, ∑ j : Ω, p j) = ∑ ω : Fin T → Ω, ∏ t : Fin T, p (ω t) :=
    Fintype.prod_sum (fun (_ : Fin T) (j : Ω) => p j)
  simpa [prodProb, hp1] using h.symm

lemma expProd_const {Ω : Type*} [Fintype Ω] {T : ℕ} {p : Ω → ℝ}
    (hp1 : ∑ j : Ω, p j = 1) (c : ℝ) : expProd (T := T) p (fun _ => c) = c := by
  unfold expProd
  rw [← Finset.sum_mul, sum_prodProb_eq_one hp1, one_mul]

lemma expProd_add {Ω : Type*} [Fintype Ω] {T : ℕ} (p : Ω → ℝ)
    (F G : (Fin T → Ω) → ℝ) :
    expProd p (fun ω => F ω + G ω) = expProd p F + expProd p G := by
  unfold expProd
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma expProd_sub {Ω : Type*} [Fintype Ω] {T : ℕ} (p : Ω → ℝ)
    (F G : (Fin T → Ω) → ℝ) :
    expProd p (fun ω => F ω - G ω) = expProd p F - expProd p G := by
  unfold expProd
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma expProd_mul_const {Ω : Type*} [Fintype Ω] {T : ℕ} (p : Ω → ℝ)
    (c : ℝ) (F : (Fin T → Ω) → ℝ) :
    expProd p (fun ω => c * F ω) = c * expProd p F := by
  unfold expProd
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

lemma expProd_nonneg {Ω : Type*} [Fintype Ω] {T : ℕ} {p : Ω → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) {F : (Fin T → Ω) → ℝ} (hF : ∀ ω, 0 ≤ F ω) :
    0 ≤ expProd p F :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (prodProb_nonneg hp0 ω) (hF ω)

lemma expProd_mono {Ω : Type*} [Fintype Ω] {T : ℕ} {p : Ω → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) {F G : (Fin T → Ω) → ℝ} (hFG : ∀ ω, F ω ≤ G ω) :
    expProd p F ≤ expProd p G :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hFG ω) (prodProb_nonneg hp0 ω)

lemma expProd_sum {Ω ι : Type*} [Fintype Ω] {T : ℕ} (p : Ω → ℝ)
    (s : Finset ι) (F : ι → (Fin T → Ω) → ℝ) :
    expProd p (fun ω => ∑ i ∈ s, F i ω) = ∑ i ∈ s, expProd p (F i) := by
  unfold expProd
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Jensen inequality for square under `expProd`. -/
lemma expProd_sq_le_sq {Ω : Type*} [Fintype Ω] {T : ℕ} {p : Ω → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : Ω, p j = 1) (F : (Fin T → Ω) → ℝ) :
    (expProd p F) ^ 2 ≤ expProd p (fun ω => F ω ^ 2) := by
  set c := expProd p F
  have hnn : 0 ≤ expProd p (fun ω => (F ω - c) ^ 2) :=
    expProd_nonneg hp0 fun ω => sq_nonneg (F ω - c)
  have hexp : expProd p (fun ω => (F ω - c) ^ 2) =
      expProd p (fun ω => F ω ^ 2) - 2 * c * expProd p F + c ^ 2 := by
    have h1 : (fun ω => (F ω - c) ^ 2) = (fun ω => F ω ^ 2 - (2 * c) * F ω + c ^ 2) := by
      funext ω; ring
    rw [h1, expProd_add, expProd_sub, expProd_mul_const, expProd_const hp1]
  linarith

private lemma prodProb_update_swap {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {T : ℕ}
    (p : Ω → ℝ) (t : Fin T) (ω : Fin T → Ω) (j : Ω) :
    prodProb p ω * p j = prodProb p (Function.update ω t j) * p (ω t) := by
  unfold prodProb
  have h1 := (Finset.mul_prod_erase Finset.univ (fun s => p (ω s)) (Finset.mem_univ t)).symm
  have h2 := (Finset.mul_prod_erase Finset.univ
    (fun s => p (Function.update ω t j s)) (Finset.mem_univ t)).symm
  rw [h1, h2, Function.update_self]
  have heq : ∏ s ∈ Finset.univ.erase t, p (Function.update ω t j s) =
      ∏ s ∈ Finset.univ.erase t, p (ω s) :=
    Finset.prod_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  rw [heq]; ring

private def swapCoordEquiv {Ω : Type*} {T : ℕ} (t : Fin T) :
    ((Fin T → Ω) × Ω) ≃ ((Fin T → Ω) × Ω) where
  toFun q := (Function.update q.1 t q.2, q.1 t)
  invFun q := (Function.update q.1 t q.2, q.1 t)
  left_inv := fun ⟨ω, j⟩ =>
    Prod.ext (by simp only [Function.update_idem, Function.update_eq_self])
      (by simp only [Function.update_self])
  right_inv := fun ⟨ω, j⟩ =>
    Prod.ext (by simp only [Function.update_idem, Function.update_eq_self])
      (by simp only [Function.update_self])

/-- Exact coordinate-conditioning identity: if `B ω j` does not depend on `ω t`, then
`𝔼[B(ω, ω_t)] = 𝔼[∑_j p(j) B(ω, j)]`. -/
lemma expProd_cond_eq_sum {Ω : Type*} [Fintype Ω] {T : ℕ} {p : Ω → ℝ}
    (hp1 : ∑ j : Ω, p j = 1) (t : Fin T) (B : (Fin T → Ω) → Ω → ℝ)
    (hB_ind : ∀ ω j j', B (Function.update ω t j) j' = B ω j') :
    expProd p (fun ω => B ω (ω t)) = expProd p (fun ω => ∑ j : Ω, p j * B ω j) := by
  classical
  have hlhs : expProd p (fun ω => B ω (ω t)) =
      ∑ q : (Fin T → Ω) × Ω, (prodProb p q.1 * p q.2) * B q.1 (q.1 t) := by
    rw [Fintype.sum_prod_type]
    unfold expProd
    refine Finset.sum_congr rfl fun ω _ => ?_
    have : ∑ j : Ω, prodProb p ω * p j * B ω (ω t) =
        prodProb p ω * (∑ j : Ω, p j) * B ω (ω t) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [this, hp1, mul_one]
  have hswap : ∑ q : (Fin T → Ω) × Ω, (prodProb p q.1 * p q.2) * B q.1 (q.1 t) =
      ∑ q : (Fin T → Ω) × Ω, (prodProb p q.1 * p q.2) * B q.1 q.2 := by
    have h := Equiv.sum_comp (swapCoordEquiv (Ω := Ω) t)
      (fun q : (Fin T → Ω) × Ω => (prodProb p q.1 * p q.2) * B q.1 q.2)
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [swapCoordEquiv, Equiv.coe_fn_mk]
    rw [← prodProb_update_swap p t q.1 q.2, hB_ind q.1 q.2 (q.1 t)]
  rw [hlhs, hswap, Fintype.sum_prod_type]
  unfold expProd
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Conditional zero-mean orthogonality under `expProd`. -/
lemma expProd_cond_eq_zero {Ω : Type*} [Fintype Ω] {T : ℕ} {p : Ω → ℝ}
    (hp1 : ∑ j : Ω, p j = 1) (t : Fin T) (B : (Fin T → Ω) → Ω → ℝ)
    (hB_ind : ∀ ω j j', B (Function.update ω t j) j' = B ω j')
    (hB_zero : ∀ ω, ∑ j : Ω, p j * B ω j = 0) :
    expProd p (fun ω => B ω (ω t)) = 0 := by
  rw [expProd_cond_eq_sum hp1 t B hB_ind]
  unfold expProd
  exact Finset.sum_eq_zero fun ω _ => by dsimp only; rw [hB_zero ω, mul_zero]

/-- Conditional upper bound under `expProd`. -/
lemma expProd_cond_le {Ω : Type*} [Fintype Ω] {T : ℕ} {p : Ω → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : Ω, p j = 1) (t : Fin T)
    (B : (Fin T → Ω) → Ω → ℝ) {C : ℝ}
    (hB_ind : ∀ ω j j', B (Function.update ω t j) j' = B ω j')
    (hB_le : ∀ ω, ∑ j : Ω, p j * B ω j ≤ C) :
    expProd p (fun ω => B ω (ω t)) ≤ C := by
  rw [expProd_cond_eq_sum hp1 t B hB_ind]
  calc expProd p (fun ω => ∑ j : Ω, p j * B ω j)
      ≤ expProd p (fun _ => C) := expProd_mono hp0 hB_le
    _ = C := expProd_const hp1 C

/-! ### 2. Matrix Frobenius & `1×1` Odd-Polynomial Sign Helpers -/

private lemma frobInner_comm_o61 {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = frobInner B A := by
  rw [frobInner_eq_sum, frobInner_eq_sum]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

private lemma frobInner_add_right_o61 {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  rw [frobInner_comm_o61, frobInner_add_left, frobInner_comm_o61 B A, frobInner_comm_o61 C A]

private lemma frobInner_sub_right_o61 {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  rw [frobInner_comm_o61, frobInner_sub_left, frobInner_comm_o61 B A, frobInner_comm_o61 C A]

private lemma frobInner_smul_right_o61 {m n : ℕ} (s : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (s • B) = s * frobInner A B := by
  rw [frobInner_comm_o61, frobInner_smul_left, frobInner_comm_o61 B A]

private lemma frobInner_zero_right_o61 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A 0 = 0 := by
  rw [frobInner_eq_sum]; simp

private lemma frobNormSq_nonneg_o61 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobNormSq A :=
  frobInner_self_nonneg A

/-- Frobenius Cauchy–Schwarz inequality. -/
lemma frobInner_le_frobNorm_mul {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B ≤ frobNorm A * frobNorm B := by
  have hcs : frobInner A B ^ 2 ≤ frobInner A A * frobInner B B := by
    rw [frobInner_eq_sum, frobInner_eq_sum, frobInner_eq_sum]
    simpa only [sq] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin n))
        (fun p => A p.1 p.2) (fun p => B p.1 p.2))
  have hrhs : (frobNorm A * frobNorm B) ^ 2 = frobInner A A * frobInner B B := by
    rw [mul_pow, frobNorm_sq, frobNorm_sq]
  have hnn : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  nlinarith [sq_nonneg (frobNorm A * frobNorm B - frobInner A B)]

lemma frobNorm_sub_le_o61 {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  have h : A - B = A + (-1 : ℝ) • B := by ext i j; simp [sub_eq_add_neg]
  rw [h]
  calc frobNorm (A + (-1 : ℝ) • B)
      ≤ frobNorm A + frobNorm ((-1 : ℝ) • B) := frobNorm_add_le A ((-1 : ℝ) • B)
    _ = frobNorm A + frobNorm B := by rw [frobNorm_smul]; norm_num

private lemma frobNormSq_add_eq {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := by
  unfold frobNormSq
  rw [frobInner_add_left, frobInner_add_right_o61, frobInner_add_right_o61,
    frobInner_comm_o61 B A]
  ring

/-- Convex squared-norm split valid for ALL `0 ≤ β < 1` (including `β = 0`). -/
lemma frobNormSq_add_le_convex {m n : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (U V : Matrix (Fin m) (Fin n) ℝ) :
    β ^ 2 * frobNormSq (U + V) ≤
      β * frobNormSq U + (β ^ 2 / (1 - β)) * frobNormSq V := by
  have h1mβ : 0 < 1 - β := by linarith
  have hnn : 0 ≤ frobNormSq ((1 - β) • U - β • V) := frobNormSq_nonneg_o61 _
  have hexp : frobNormSq ((1 - β) • U - β • V) =
      (1 - β) ^ 2 * frobNormSq U - 2 * β * (1 - β) * frobInner U V + β ^ 2 * frobNormSq V := by
    unfold frobNormSq
    rw [frobInner_sub_left, frobInner_sub_right_o61, frobInner_sub_right_o61,
      frobInner_smul_left, frobInner_smul_right_o61, frobInner_smul_left,
      frobInner_smul_right_o61, frobInner_smul_left, frobInner_smul_right_o61,
      frobInner_smul_left, frobInner_smul_right_o61, frobInner_comm_o61 V U]
    ring
  have hmul : (1 - β) * (β ^ 2 * frobNormSq (U + V)) ≤
      (1 - β) * (β * frobNormSq U + (β ^ 2 / (1 - β)) * frobNormSq V) := by
    have hrhs : (1 - β) * (β * frobNormSq U + (β ^ 2 / (1 - β)) * frobNormSq V) =
        β * (1 - β) * frobNormSq U + β ^ 2 * frobNormSq V := by
      field_simp [h1mβ.ne']
    rw [hrhs, frobNormSq_add_eq]
    have hdiff :
        (β * (1 - β) * frobNormSq U + β ^ 2 * frobNormSq V) -
        (1 - β) * (β ^ 2 * (frobNormSq U + 2 * frobInner U V + frobNormSq V)) =
        β * ((1 - β) ^ 2 * frobNormSq U - 2 * β * (1 - β) * frobInner U V +
          β ^ 2 * frobNormSq V) := by ring
    nlinarith [mul_nonneg hβ0 (hexp ▸ hnn)]
  exact le_of_mul_le_mul_left hmul h1mβ

private lemma nsScalar_odd_o61 (a b c s : ℝ) :
    nsScalar a b c (-s) = -nsScalar a b c s := by
  unfold nsScalar; ring

private lemma nsScalar_iter_odd_o61 (a b c : ℝ) (k : ℕ) (s : ℝ) :
    (nsScalar a b c)^[k] (-s) = -(nsScalar a b c)^[k] s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, nsScalar_odd_o61]

private lemma nsIter_one_by_one (a b c : ℝ) (k : ℕ) (s : ℝ) :
    nsIter a b c k (fun (_ _ : Fin 1) => s) = fun _ _ => (nsScalar a b c)^[k] s := by
  unfold nsIter
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext i j; fin_cases i; fin_cases j
    simp [nsMatPoly, nsScalar, Matrix.mul_apply]; ring

/-- Exact `1×1` sign action of Frobenius-normalized `NS_k` for ANY odd quintic polynomial `(a, b, c)`. -/
lemma frobNormNS_one_by_one (a b c : ℝ) (k : ℕ) (G : Matrix (Fin 1) (Fin 1) ℝ) :
    frobNormNS a b c k G 0 0 =
      if G 0 0 = 0 then 0
      else if 0 < G 0 0 then (nsScalar a b c)^[k] 1
      else -(nsScalar a b c)^[k] 1 := by
  have hfn : frobNorm G = |G 0 0| := by
    unfold frobNorm
    rw [frobInner_eq_sum]
    have hsum : ∑ p : Fin 1 × Fin 1, G p.1 p.2 * G p.1 p.2 = G 0 0 * G 0 0 := by
      simp [Fintype.sum_prod_type]
    rw [hsum, Real.sqrt_mul_self_eq_abs]
  unfold frobNormNS
  rw [hfn]
  by_cases h0 : G 0 0 = 0
  · simp [h0]
  · have habs : |G 0 0| ≠ 0 := abs_ne_zero.mpr h0
    simp only [h0, habs, ↓reduceIte]
    by_cases hpos : 0 < G 0 0
    · have hmat : |G 0 0|⁻¹ • G = fun (_ _ : Fin 1) => (1 : ℝ) := by
        ext i j; fin_cases i; fin_cases j
        simp [abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
      rw [hmat, nsIter_one_by_one]; simp [hpos]
    · have hneg : G 0 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
      have hmat : |G 0 0|⁻¹ • G = fun (_ _ : Fin 1) => (-1 : ℝ) := by
        ext i j; fin_cases i; fin_cases j
        simp [abs_of_neg hneg]
        field_simp [hneg.ne]
      rw [hmat, nsIter_one_by_one, nsScalar_iter_odd_o61]; simp [hpos]

private lemma sum_range_le_of_rec {T : ℕ} (hT : 0 < T) {β c d0 : ℝ} {d : ℕ → ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hd_nn : ∀ t < T, 0 ≤ d t)
    (h0 : d 0 ≤ d0) (hrec : ∀ t, t + 1 < T → d (t + 1) ≤ β * d t + c) :
    ∑ t ∈ Finset.range T, d t ≤ (d0 + c * ((T - 1 : ℕ) : ℝ)) / (1 - β) := by
  cases T with
  | zero => exact (Nat.lt_irrefl 0 hT).elim
  | succ k =>
    have h1mβ : 0 < 1 - β := by linarith
    have hsum1 : ∑ t ∈ Finset.range (k + 1), d t = d 0 + ∑ t ∈ Finset.range k, d (t + 1) := by
      rw [Finset.sum_range_succ']; ring
    have hsum2 : ∑ t ∈ Finset.range k, d (t + 1) ≤
        β * ∑ t ∈ Finset.range k, d t + c * (k : ℝ) := by
      calc ∑ t ∈ Finset.range k, d (t + 1)
          ≤ ∑ t ∈ Finset.range k, (β * d t + c) :=
            Finset.sum_le_sum fun t ht => hrec t (by
              have := Finset.mem_range.mp ht; omega)
        _ = β * ∑ t ∈ Finset.range k, d t + c * (k : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
    have hsub : ∑ t ∈ Finset.range k, d t ≤ ∑ t ∈ Finset.range (k + 1), d t := by
      rw [Finset.sum_range_succ]
      linarith [hd_nn k (Nat.lt_succ_self k)]
    have hmul : (1 - β) * ∑ t ∈ Finset.range (k + 1), d t ≤ d0 + c * (k : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hsub hβ0]
    exact (le_div_iff₀ h1mβ).mpr (by simpa [mul_comm] using hmul)

private lemma exists_lt_le_of_avg_le {T : ℕ} (hT : 0 < T) {g : ℕ → ℝ} {B : ℝ}
    (havg : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, g t ≤ B) :
    ∃ t < T, g t ≤ B := by
  by_contra h
  push_neg at h
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum_gt : (T : ℝ) * B < ∑ t ∈ Finset.range T, g t := by
    have hne : (Finset.range T).Nonempty := ⟨0, Finset.mem_range.mpr hT⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun t ht => h t (Finset.mem_range.mp ht))
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hlt
  have hsum_le : ∑ t ∈ Finset.range T, g t ≤ (T : ℝ) * B := by
    have := mul_le_mul_of_nonneg_left havg hT_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hT_pos.ne', one_mul] at this
    exact this
  linarith

private lemma frobSmooth_implies_specSmooth {m n : ℕ} {γ L_F η : ℝ}
    (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hL_F : 0 ≤ L_F)
    (hfs : ∀ W Δ, f (W + Δ) ≤ f W + frobInner (grad W) Δ + (L_F / 2) * frobNormSq Δ)
    (W X : Matrix (Fin m) (Fin n) ℝ) (hX : SpecLe X γ) :
    f (W - η • X) ≤
      f W - η * frobInner (grad W) X + ((L_F * (min m n : ℝ)) / 2) * (η * γ) ^ 2 := by
  have hsub : W - η • X = W + (-η) • X := by ext i j; simp [sub_eq_add_neg]
  rw [hsub]
  have h1 := hfs W ((-η) • X)
  have hlin : frobInner (grad W) ((-η) • X) = -η * frobInner (grad W) X := by
    rw [frobInner_smul_right_o61]
  have hfn : frobNormSq X ≤ γ ^ 2 * (min m n : ℝ) := by
    by_cases hγ : γ = 0
    · rw [hγ]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      have hX0 : X = 0 := by
        ext i j
        have h := hX.2 (Pi.single j 1)
        rw [hγ] at h; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul] at h
        have hsum : ∑ r : Fin m, (X r j) ^ 2 ≤ 0 := by
          simpa [dotProduct, Matrix.mulVec, Pi.single_apply, sq] using h
        have hi : (X i j) ^ 2 ≤ 0 :=
          (Finset.single_le_sum (fun r _ => sq_nonneg (X r j)) (Finset.mem_univ i)).trans hsum
        exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg (X i j)))
      rw [hX0, frobNormSq_eq_sum]; simp
    · have hγ_pos : 0 < γ := lt_of_le_of_ne hX.1 (Ne.symm hγ)
      have hsc : SpecLe (γ⁻¹ • X) 1 := by
        refine ⟨by norm_num, fun v => ?_⟩
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        have h := hX.2 v
        have hinv : (γ⁻¹) ^ 2 * (γ ^ 2 * dotProduct v v) = dotProduct v v := by
          field_simp [hγ_pos.ne']
        nlinarith [sq_nonneg γ⁻¹]
      have hle := frobNormSq_le_min_of_specLe_one hsc
      have hfsc : frobNormSq (γ⁻¹ • X) = (γ⁻¹) ^ 2 * frobNormSq X := by
        unfold frobNormSq; rw [frobInner_smul_left, frobInner_smul_right_o61]; ring
      rw [hfsc] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg γ)
      have hcancel : γ ^ 2 * ((γ⁻¹) ^ 2 * frobNormSq X) = frobNormSq X := by
        field_simp [hγ_pos.ne']
      linarith
  have hfn_sc : frobNormSq ((-η) • X) = η ^ 2 * frobNormSq X := by
    unfold frobNormSq; rw [frobInner_smul_left, frobInner_smul_right_o61]; ring
  have hq : (L_F / 2) * (η ^ 2 * frobNormSq X) ≤
      ((L_F * (min m n : ℝ)) / 2) * (η * γ) ^ 2 := by
    have hc : 0 ≤ L_F / 2 * η ^ 2 := mul_nonneg (div_nonneg hL_F (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg η)
    have hmul := mul_le_mul_of_nonneg_left hfn hc
    have hrew : ((L_F * (min m n : ℝ)) / 2) * (η * γ) ^ 2 =
        (L_F / 2 * η ^ 2) * (γ ^ 2 * (min m n : ℝ)) := by ring
    have hrew2 : (L_F / 2) * (η ^ 2 * frobNormSq X) =
        (L_F / 2 * η ^ 2) * frobNormSq X := by ring
    linarith [hmul, hrew, hrew2]
  rw [hfn_sc, hlin] at h1
  linarith [h1, hq]

/-! ### 3. EMA Momentum Finite-`NS_k` Dynamics & Deterministic Convergence -/

/-- State `(W, M)` of EMA-momentum finite-`NS_k` `Muon`. -/
@[ext]
structure MomNSState (m n : ℕ) where
  W : Matrix (Fin m) (Fin n) ℝ
  M : Matrix (Fin m) (Fin n) ℝ

/-- One step of EMA-momentum Frobenius-normalized finite-`NS_k` `Muon`:
`M' = β M + (1 - β) (∇f(W) + ξ)`, `X' = frobNormNS a b c k M'`, `W' = W - η X'`. -/
noncomputable def momNSStep {m n : ℕ}
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (a b c : ℝ) (k : ℕ) (β η : ℝ) (st : MomNSState m n)
    (ξ : Matrix (Fin m) (Fin n) ℝ) : MomNSState m n :=
  let M' := β • st.M + (1 - β) • (grad st.W + ξ)
  let X' := frobNormNS a b c k M'
  ⟨st.W - η • X', M'⟩

/-- Deterministic trajectory of EMA-momentum finite-`NS_k` `Muon`. -/
noncomputable def detMomNSRun {m n : ℕ}
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (a b c : ℝ) (k : ℕ) (β η : ℝ)
    (W₀ M₀ : Matrix (Fin m) (Fin n) ℝ) : ℕ → MomNSState m n
  | 0 => ⟨W₀, M₀⟩
  | t + 1 => momNSStep grad a b c k β η (detMomNSRun grad a b c k β η W₀ M₀ t) 0

/-- Stochastic trajectory of EMA-momentum finite-`NS_k` `Muon` on sample path `ω : Fin T → Ω`. -/
noncomputable def stochMomNSRun {m n T : ℕ} {Ω : Type*}
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (ξ : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (a b c : ℝ) (k : ℕ) (β η : ℝ)
    (W₀ M₀ : Matrix (Fin m) (Fin n) ℝ) (ω : Fin T → Ω) : ℕ → MomNSState m n
  | 0 => ⟨W₀, M₀⟩
  | t + 1 =>
    if ht : t < T then
      let st := stochMomNSRun grad ξ a b c k β η W₀ M₀ ω t
      momNSStep grad a b c k β η st (ξ t st.W (ω ⟨t, ht⟩))
    else
      stochMomNSRun grad ξ a b c k β η W₀ M₀ ω t

/-- Causality: state at time `s ≤ t.val` does not depend on sample `ω t`. -/
lemma stochMomNSRun_update_of_le {m n T : ℕ} {Ω : Type*}
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (ξ : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (a b c : ℝ) (k : ℕ) (β η : ℝ)
    (W₀ M₀ : Matrix (Fin m) (Fin n) ℝ) (ω : Fin T → Ω) (t : Fin T) (j : Ω) :
    ∀ s : ℕ, s ≤ t.val →
      stochMomNSRun grad ξ a b c k β η W₀ M₀ (Function.update ω t j) s =
        stochMomNSRun grad ξ a b c k β η W₀ M₀ ω s
  | 0, _ => rfl
  | s + 1, hs => by
    have hsT : s < T := lt_of_lt_of_le (Nat.lt_succ_self s) (le_trans hs t.isLt.le)
    have hne : (⟨s, hsT⟩ : Fin T) ≠ t := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    simp only [stochMomNSRun, hsT, dite_true]
    rw [stochMomNSRun_update_of_le grad ξ a b c k β η W₀ M₀ ω t j s (by omega),
      Function.update_of_ne hne]

/-- **O61 Theorem 1 (`detMomNS_stationarity_rate`)**: Non-asymptotic non-convex convergence of
deterministic EMA-momentum Frobenius-normalized finite-`NS_k` `Muon` for ALL `m, n, k : ℕ`,
`T ≥ 1`, `0 ≤ β < 1`, `η > 0`, and arbitrary `W₀, M₀` (zero `σ_min` floor, zero exact-polar
assumption). -/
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
    (∃ t < T, frobNorm (grad (run t).W) ≤ momB + errB) := by
  intro run sr errB momB
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have h1mβ : 0 < 1 - β := by linarith
  have hsr_nn : 0 ≤ sr := Real.sqrt_nonneg _
  let D : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => (run (t + 1)).M - grad (run t).W
  have hcert : ∀ t : ℕ,
      let X := frobNormNS a b c k (run (t + 1)).M
      α * frobNorm (run (t + 1)).M ≤ frobInner (run (t + 1)).M X ∧
      frobNorm X ≤ γ * sr ∧
      SpecLe X γ := fun t => by
    have hc := frobNormNS_cert_of_band hα.le hγ hband (run (t + 1)).M
    refine ⟨hc.1, ?_, hc.2.2⟩
    have hsq : frobNorm (frobNormNS a b c k (run (t + 1)).M) ^ 2 ≤ (γ * sr) ^ 2 := by
      dsimp only [sr]
      rw [frobNorm_sq, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ min (m : ℝ) (n : ℝ))]
      exact hc.2.1
    nlinarith [frobNorm_nonneg (frobNormNS a b c k (run (t + 1)).M), mul_nonneg hγ hsr_nn]
  have hD0 : frobNorm (D 0) ≤ β * frobNorm (M₀ - grad W₀) := by
    have heq : D 0 = β • (M₀ - grad W₀) := by
      dsimp only [D, run, detMomNSRun, momNSStep]
      ext i j; simp; ring
    rw [heq, frobNorm_smul, abs_of_nonneg hβ0]
  have hDrec : ∀ t, t + 1 < T →
      frobNorm (D (t + 1)) ≤ β * frobNorm (D t) + β * L_F * γ * sr * η := fun t _ => by
    have heq : D (t + 1) = β • (D t + (grad (run t).W - grad (run (t + 1)).W)) := by
      dsimp only [D, run, detMomNSRun, momNSStep]
      ext i j; simp; ring
    have hstepW : (run (t + 1)).W = (run t).W - η • frobNormNS a b c k (run (t + 1)).M := rfl
    have hdiffG : frobNorm (grad (run t).W - grad (run (t + 1)).W) ≤ L_F * γ * sr * η := by
      calc frobNorm (grad (run t).W - grad (run (t + 1)).W)
          ≤ L_F * frobNorm ((run t).W - (run (t + 1)).W) := hlip _ _
        _ = L_F * (η * frobNorm (frobNormNS a b c k (run (t + 1)).M)) := by
            congr 1
            have : (run t).W - (run (t + 1)).W = η • frobNormNS a b c k (run (t + 1)).M := by
              rw [hstepW]; ext i j; simp
            rw [this, frobNorm_smul, abs_of_nonneg hη.le]
        _ ≤ L_F * (η * (γ * sr)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcert t).2.1 hη.le) hLF
        _ = L_F * γ * sr * η := by ring
    rw [heq, frobNorm_smul, abs_of_nonneg hβ0]
    have htri := frobNorm_add_le (D t) (grad (run t).W - grad (run (t + 1)).W)
    nlinarith
  have hDsum := sum_range_le_of_rec hT hβ0 hβ1 (fun t _ => frobNorm_nonneg (D t)) hD0 hDrec
  have hDavg : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, frobNorm (D t) ≤ errB := by
    have htm1 : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Nat.sub_le T 1)
    have hnn_c : 0 ≤ β * L_F * γ * sr * η := by positivity
    have hnum : β * frobNorm (M₀ - grad W₀) + β * L_F * γ * sr * η * ((T - 1 : ℕ) : ℝ) ≤
        β * frobNorm (M₀ - grad W₀) + β * L_F * γ * sr * η * (T : ℝ) := by
      nlinarith
    have h1 : ∑ t ∈ Finset.range T, frobNorm (D t) ≤
        (β * frobNorm (M₀ - grad W₀) + β * L_F * γ * sr * η * (T : ℝ)) / (1 - β) :=
      hDsum.trans (div_le_div_of_nonneg_right hnum h1mβ.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hT_pos.le)
    refine h2.trans_eq ?_
    dsimp only [errB]; field_simp [hT_pos.ne', h1mβ.ne']; ring
  have hstep : ∀ t : ℕ,
      η * α * frobNorm (run (t + 1)).M ≤
        f (run t).W - f (run (t + 1)).W + (L_s / 2) * (η * γ) ^ 2 +
          η * γ * sr * frobNorm (D t) := fun t => by
    set X := frobNormNS a b c k (run (t + 1)).M
    have hW : (run (t + 1)).W = (run t).W - η • X := rfl
    have hsm := hsmooth (run t).W X (hcert t).2.2
    rw [← hW] at hsm
    have hGeq : grad (run t).W = (run (t + 1)).M - D t := by
      dsimp only [D]; ext i j; simp
    have halign : α * frobNorm (run (t + 1)).M - γ * sr * frobNorm (D t) ≤
        frobInner (grad (run t).W) X := by
      rw [hGeq, frobInner_sub_left]
      have h1 := (hcert t).1
      have h2 := frobInner_le_frobNorm_mul (D t) X
      have h3 : frobNorm (D t) * frobNorm X ≤ frobNorm (D t) * (γ * sr) :=
        mul_le_mul_of_nonneg_left (hcert t).2.1 (frobNorm_nonneg _)
      linarith
    have hmul := mul_le_mul_of_nonneg_left halign hη.le
    linarith
  have htele : η * α * ∑ t ∈ Finset.range T, frobNorm (run (t + 1)).M ≤
      Δ + (L_s / 2) * (η * γ) ^ 2 * (T : ℝ) +
        η * γ * sr * ∑ t ∈ Finset.range T, frobNorm (D t) := by
    have hind : ∀ j : ℕ,
        η * α * ∑ t ∈ Finset.range j, frobNorm (run (t + 1)).M ≤
          f (run 0).W - f (run j).W + (L_s / 2) * (η * γ) ^ 2 * (j : ℝ) +
            η * γ * sr * ∑ t ∈ Finset.range j, frobNorm (D t) := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
        linarith [ih, hstep j]
    have h := hind T
    have hf0 : f (run 0).W = f W₀ := rfl
    linarith [h, hΔ_ge, hf_lo (run T).W, hf0]
  have hMavg : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, frobNorm (run (t + 1)).M ≤ momB := by
    have hηα : 0 < η * α * (T : ℝ) := by positivity
    have hdiv : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, frobNorm (run (t + 1)).M ≤
        Δ / (α * η * (T : ℝ)) + (L_s * γ ^ 2 / (2 * α)) * η +
          (γ * sr / α) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, frobNorm (D t)) := by
      have hmul := mul_le_mul_of_nonneg_left htele (inv_nonneg.mpr hηα.le)
      have hlhs : (η * α * (T : ℝ))⁻¹ * (η * α * ∑ t ∈ Finset.range T, frobNorm (run (t + 1)).M) =
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, frobNorm (run (t + 1)).M := by
        field_simp [hη.ne', hα.ne', hT_pos.ne']
      have hrhs : (η * α * (T : ℝ))⁻¹ *
          (Δ + (L_s / 2) * (η * γ) ^ 2 * (T : ℝ) +
            η * γ * sr * ∑ t ∈ Finset.range T, frobNorm (D t)) =
          Δ / (α * η * (T : ℝ)) + (L_s * γ ^ 2 / (2 * α)) * η +
            (γ * sr / α) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, frobNorm (D t)) := by
        field_simp [hη.ne', hα.ne', hT_pos.ne']
      linarith
    have hscale : 0 ≤ γ * sr / α := by positivity
    exact hdiv.trans (by dsimp only [momB]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hDavg hscale))
  have hGavg : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, frobNorm (grad (run t).W) ≤ momB + errB := by
    have hpw : ∀ t ∈ Finset.range T,
        frobNorm (grad (run t).W) ≤ frobNorm (run (t + 1)).M + frobNorm (D t) := fun t _ => by
      have heq : grad (run t).W = (run (t + 1)).M - D t := by
        dsimp only [D]; ext i j; simp
      rw [heq]; exact frobNorm_sub_le_o61 _ _
    have hsum : ∑ t ∈ Finset.range T, frobNorm (grad (run t).W) ≤
        ∑ t ∈ Finset.range T, frobNorm (run (t + 1)).M + ∑ t ∈ Finset.range T, frobNorm (D t) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hpw
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hT_pos.le)
    linarith [mul_add (T : ℝ)⁻¹ (∑ t ∈ Finset.range T, frobNorm (run (t + 1)).M)
      (∑ t ∈ Finset.range T, frobNorm (D t))]
  exact ⟨hMavg, hGavg, exists_lt_le_of_avg_le hT hGavg⟩

/-- Explicit `O(1 / √T)` tuned corollary of `detMomNS_stationarity_rate` at `η = 1 / √T`. -/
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
    (∃ t < T, frobNorm (grad (run t).W) ≤ C / Real.sqrt (T : ℝ)) := by
  intro run sr C
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hsq_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsq_ge1 : 1 ≤ Real.sqrt (T : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (T : ℝ) := Real.sqrt_le_sqrt hT_ge1
  have hdet := detMomNS_stationarity_rate hT hα hγ hband hβ0 hβ1 (inv_pos.mpr hsq_pos) hLs hLF
    f grad W₀ M₀ hΔ_ge hf_lo hsmooth hlip
  have h1 : Δ / (α * (Real.sqrt (T : ℝ))⁻¹ * (T : ℝ)) = (Δ / α) / Real.sqrt (T : ℝ) := by
    have hsq2 : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
    calc Δ / (α * (Real.sqrt (T : ℝ))⁻¹ * (T : ℝ))
        = Δ / (α * (Real.sqrt (T : ℝ))⁻¹ * Real.sqrt (T : ℝ) ^ 2) := by rw [hsq2]
      _ = (Δ / α) / Real.sqrt (T : ℝ) := by field_simp [hα.ne', hsq_pos.ne']
  have h2 : (L_s * γ ^ 2 / (2 * α)) * (Real.sqrt (T : ℝ))⁻¹ =
      (L_s * γ ^ 2 / (2 * α)) / Real.sqrt (T : ℝ) := div_eq_mul_inv _ _ |>.symm
  have h3 : frobNorm (M₀ - grad W₀) / (T : ℝ) ≤ frobNorm (M₀ - grad W₀) / Real.sqrt (T : ℝ) := by
    refine div_le_div_of_nonneg_left (frobNorm_nonneg _) hsq_pos ?_
    have hsq2 : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
    nlinarith
  have hcoef_nn : 0 ≤ (1 + γ * sr / α) * (β / (1 - β)) := by
    have h1mβ : 0 < 1 - β := by linarith
    positivity
  have hle :
      (Δ / (α * (Real.sqrt (T : ℝ))⁻¹ * (T : ℝ)) +
        (L_s * γ ^ 2 / (2 * α)) * (Real.sqrt (T : ℝ))⁻¹ +
        (γ * sr / α) * ((β / (1 - β)) *
          (L_F * γ * sr * (Real.sqrt (T : ℝ))⁻¹ + frobNorm (M₀ - grad W₀) / (T : ℝ)))) +
      (β / (1 - β)) *
        (L_F * γ * sr * (Real.sqrt (T : ℝ))⁻¹ + frobNorm (M₀ - grad W₀) / (T : ℝ)) ≤
      C / Real.sqrt (T : ℝ) := by
    have hfactor :
        (Δ / (α * (Real.sqrt (T : ℝ))⁻¹ * (T : ℝ)) +
          (L_s * γ ^ 2 / (2 * α)) * (Real.sqrt (T : ℝ))⁻¹ +
          (γ * sr / α) * ((β / (1 - β)) *
            (L_F * γ * sr * (Real.sqrt (T : ℝ))⁻¹ + frobNorm (M₀ - grad W₀) / (T : ℝ)))) +
        (β / (1 - β)) *
          (L_F * γ * sr * (Real.sqrt (T : ℝ))⁻¹ + frobNorm (M₀ - grad W₀) / (T : ℝ)) =
        (Δ / α) / Real.sqrt (T : ℝ) + (L_s * γ ^ 2 / (2 * α)) / Real.sqrt (T : ℝ) +
          (1 + γ * sr / α) * (β / (1 - β)) *
            (L_F * γ * sr / Real.sqrt (T : ℝ) + frobNorm (M₀ - grad W₀) / (T : ℝ)) := by
      rw [h1, h2, ← div_eq_mul_inv (L_F * γ * sr) (Real.sqrt (T : ℝ))]; ring
    rw [hfactor]
    dsimp only [C]
    have hsplit :
        (Δ / α + L_s * γ ^ 2 / (2 * α) +
          (1 + γ * sr / α) * (β / (1 - β)) * (L_F * γ * sr + frobNorm (M₀ - grad W₀))) /
            Real.sqrt (T : ℝ) =
        (Δ / α) / Real.sqrt (T : ℝ) + (L_s * γ ^ 2 / (2 * α)) / Real.sqrt (T : ℝ) +
          (1 + γ * sr / α) * (β / (1 - β)) *
            (L_F * γ * sr / Real.sqrt (T : ℝ) + frobNorm (M₀ - grad W₀) / Real.sqrt (T : ℝ)) := by
      field_simp [hsq_pos.ne']
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_left h3 hcoef_nn]
  have havg : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, frobNorm (grad (run t).W) ≤
      C / Real.sqrt (T : ℝ) := hdet.2.1.trans hle
  exact ⟨havg, exists_lt_le_of_avg_le hT havg⟩

/-! ### 4. Stochastic Momentum Finite-`NS_k` Convergence (`O(T^{-1/4})`) -/

set_option maxHeartbeats 400000 in
/-- **O61 Theorem 2 (`stochMomNS_stationarity_rate`)**: General non-convex convergence of
stochastic EMA-momentum Frobenius-normalized finite-`NS_k` `Muon` over any finite product law
`(Ω, p)` and conditionally-unbiased variance-`σ²` (possibly state-dependent!) noise oracle `ξ`. -/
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
    (∃ t < T, expProd p (fun ω => frobNorm (grad (run ω t).W)) ≤ momB + errB) := by
  intro run sr errB momB
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have h1mβ : 0 < 1 - β := by linarith
  have hsr_nn : 0 ≤ sr := Real.sqrt_nonneg _
  let D : ℕ → (Fin T → Ω) → Matrix (Fin m) (Fin n) ℝ :=
    fun t ω => (run ω (t + 1)).M - grad (run ω t).W
  let d : ℕ → ℝ := fun t => expProd p (fun ω => frobNormSq (D t ω))
  have hcert : ∀ t : ℕ, ∀ ω : Fin T → Ω,
      let X := frobNormNS a b c k (run ω (t + 1)).M
      α * frobNorm (run ω (t + 1)).M ≤ frobInner (run ω (t + 1)).M X ∧
      frobNorm X ≤ γ * sr ∧
      SpecLe X γ := fun t ω => by
    have hc := frobNormNS_cert_of_band hα.le hγ hband (run ω (t + 1)).M
    refine ⟨hc.1, ?_, hc.2.2⟩
    have hsq : frobNorm (frobNormNS a b c k (run ω (t + 1)).M) ^ 2 ≤ (γ * sr) ^ 2 := by
      dsimp only [sr]
      rw [frobNorm_sq, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ min (m : ℝ) (n : ℝ))]
      exact hc.2.1
    nlinarith [frobNorm_nonneg (frobNormNS a b c k (run ω (t + 1)).M), mul_nonneg hγ hsr_nn]
  have hξ_inner_zero : ∀ t < T, ∀ U W : Matrix (Fin m) (Fin n) ℝ,
      ∑ j : Ω, p j * frobInner U (ξ t W j) = 0 := fun t ht U W => by
    have h0 := hξ_zero t ht W
    have hsum : ∑ j : Ω, p j * frobInner U (ξ t W j) =
        frobInner U (∑ j : Ω, p j • ξ t W j) := by
      have hgen : ∀ s : Finset Ω,
          ∑ j ∈ s, p j * frobInner U (ξ t W j) = frobInner U (∑ j ∈ s, p j • ξ t W j) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp [frobInner_zero_right_o61]
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, frobInner_add_right_o61,
            frobInner_smul_right_o61, ih]
      exact hgen Finset.univ
    rw [hsum, h0, frobInner_zero_right_o61]
  have hd0 : d 0 ≤ β ^ 2 * frobNormSq (M₀ - grad W₀) + (1 - β) ^ 2 * σ ^ 2 := by
    let t0 : Fin T := ⟨0, hT⟩
    have hD0_eq : ∀ ω : Fin T → Ω,
        D 0 ω = β • (M₀ - grad W₀) + (1 - β) • ξ 0 W₀ (ω t0) := fun ω => by
      dsimp only [D, run, stochMomNSRun, momNSStep, t0]
      simp only [hT, dite_true]
      ext i j; simp; ring
    have hexp : (fun ω => frobNormSq (D 0 ω)) = fun ω =>
        β ^ 2 * frobNormSq (M₀ - grad W₀) +
        (2 * β * (1 - β) * frobInner (M₀ - grad W₀) (ξ 0 W₀ (ω t0))) +
        (1 - β) ^ 2 * frobNormSq (ξ 0 W₀ (ω t0)) := by
      funext ω
      rw [hD0_eq ω, frobNormSq_add_eq]
      unfold frobNormSq
      rw [frobInner_smul_left, frobInner_smul_right_o61,
        frobInner_smul_left, frobInner_smul_right_o61,
        frobInner_smul_left, frobInner_smul_right_o61]
      ring
    have hcross : expProd p (fun ω =>
        2 * β * (1 - β) * frobInner (M₀ - grad W₀) (ξ 0 W₀ (ω t0))) = 0 := by
      refine expProd_cond_eq_zero hp1 t0
        (fun _ j => 2 * β * (1 - β) * frobInner (M₀ - grad W₀) (ξ 0 W₀ j))
        (fun _ _ _ => rfl) (fun _ => ?_)
      rw [show (∑ j : Ω, p j * (2 * β * (1 - β) * frobInner (M₀ - grad W₀) (ξ 0 W₀ j))) =
          (2 * β * (1 - β)) * ∑ j : Ω, p j * frobInner (M₀ - grad W₀) (ξ 0 W₀ j) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring]
      rw [hξ_inner_zero 0 hT (M₀ - grad W₀) W₀, mul_zero]
    have hvar : expProd p (fun ω => (1 - β) ^ 2 * frobNormSq (ξ 0 W₀ (ω t0))) ≤
        (1 - β) ^ 2 * σ ^ 2 := by
      refine expProd_cond_le hp0 hp1 t0
        (fun _ j => (1 - β) ^ 2 * frobNormSq (ξ 0 W₀ j))
        (fun _ _ _ => rfl) (fun _ => ?_)
      rw [show (∑ j : Ω, p j * ((1 - β) ^ 2 * frobNormSq (ξ 0 W₀ j))) =
          (1 - β) ^ 2 * ∑ j : Ω, p j * frobNormSq (ξ 0 W₀ j) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring]
      exact mul_le_mul_of_nonneg_left (hξ_var 0 hT W₀) (sq_nonneg _)
    dsimp only [d]
    rw [hexp, expProd_add, expProd_add, expProd_const hp1, hcross]
    linarith
  have hdrec : ∀ t : ℕ, t + 1 < T →
      d (t + 1) ≤ β * d t +
        ((β ^ 2 / (1 - β)) * (L_F * γ * sr * η) ^ 2 + (1 - β) ^ 2 * σ ^ 2) := fun t ht1 => by
    have ht : t < T := Nat.lt_of_succ_lt ht1
    let tf : Fin T := ⟨t + 1, ht1⟩
    let U : (Fin T → Ω) → Matrix (Fin m) (Fin n) ℝ :=
      fun ω => D t ω + (grad (run ω t).W - grad (run ω (t + 1)).W)
    have hU_ind : ∀ ω j, U (Function.update ω tf j) = U ω := fun ω j => by
      have h0 : run (Function.update ω tf j) t = run ω t :=
        stochMomNSRun_update_of_le grad ξ a b c k β η W₀ M₀ ω tf j t (Nat.le_succ t)
      have h1 : run (Function.update ω tf j) (t + 1) = run ω (t + 1) :=
        stochMomNSRun_update_of_le grad ξ a b c k β η W₀ M₀ ω tf j (t + 1) le_rfl
      simp only [U, D, h0, h1]
    have hW_ind : ∀ ω j, (run (Function.update ω tf j) (t + 1)).W = (run ω (t + 1)).W :=
      fun ω j => congrArg MomNSState.W
        (stochMomNSRun_update_of_le grad ξ a b c k β η W₀ M₀ ω tf j (t + 1) le_rfl)
    have hD_eq : ∀ ω : Fin T → Ω,
        D (t + 1) ω = β • U ω + (1 - β) • ξ (t + 1) (run ω (t + 1)).W (ω tf) := fun ω => by
      change (run ω (t + 2)).M - grad (run ω (t + 1)).W =
        β • U ω + (1 - β) • ξ (t + 1) (run ω (t + 1)).W (ω tf)
      have hst : run ω (t + 2) =
          momNSStep grad a b c k β η (run ω (t + 1)) (ξ (t + 1) (run ω (t + 1)).W (ω tf)) := by
        simp only [run, stochMomNSRun, ht1, dite_true, tf]
      rw [hst]; dsimp only [momNSStep, U, D]; ext i j; simp; ring
    have hexp : (fun ω => frobNormSq (D (t + 1) ω)) = fun ω =>
        β ^ 2 * frobNormSq (U ω) +
        (2 * β * (1 - β) * frobInner (U ω) (ξ (t + 1) (run ω (t + 1)).W (ω tf))) +
        (1 - β) ^ 2 * frobNormSq (ξ (t + 1) (run ω (t + 1)).W (ω tf)) := by
      funext ω
      rw [hD_eq ω, frobNormSq_add_eq]
      unfold frobNormSq
      rw [frobInner_smul_left, frobInner_smul_right_o61,
        frobInner_smul_left, frobInner_smul_right_o61,
        frobInner_smul_left, frobInner_smul_right_o61]
      ring
    have hcross : expProd p (fun ω =>
        2 * β * (1 - β) * frobInner (U ω) (ξ (t + 1) (run ω (t + 1)).W (ω tf))) = 0 := by
      refine expProd_cond_eq_zero hp1 tf
        (fun ω j => 2 * β * (1 - β) * frobInner (U ω) (ξ (t + 1) (run ω (t + 1)).W j))
        (fun ω j j' => by dsimp only; rw [hU_ind ω j, hW_ind ω j]) (fun ω => ?_)
      rw [show (∑ j : Ω, p j *
            (2 * β * (1 - β) * frobInner (U ω) (ξ (t + 1) (run ω (t + 1)).W j))) =
          (2 * β * (1 - β)) *
            ∑ j : Ω, p j * frobInner (U ω) (ξ (t + 1) (run ω (t + 1)).W j) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring]
      rw [hξ_inner_zero (t + 1) ht1 (U ω) (run ω (t + 1)).W, mul_zero]
    have hvar : expProd p (fun ω =>
        (1 - β) ^ 2 * frobNormSq (ξ (t + 1) (run ω (t + 1)).W (ω tf))) ≤
        (1 - β) ^ 2 * σ ^ 2 := by
      refine expProd_cond_le hp0 hp1 tf
        (fun ω j => (1 - β) ^ 2 * frobNormSq (ξ (t + 1) (run ω (t + 1)).W j))
        (fun ω j j' => by dsimp only; rw [hW_ind ω j]) (fun ω => ?_)
      rw [show (∑ j : Ω, p j * ((1 - β) ^ 2 * frobNormSq (ξ (t + 1) (run ω (t + 1)).W j))) =
          (1 - β) ^ 2 * ∑ j : Ω, p j * frobNormSq (ξ (t + 1) (run ω (t + 1)).W j) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring]
      exact mul_le_mul_of_nonneg_left (hξ_var (t + 1) ht1 (run ω (t + 1)).W) (sq_nonneg _)
    have hmain : ∀ ω : Fin T → Ω,
        β ^ 2 * frobNormSq (U ω) ≤
          β * frobNormSq (D t ω) + (β ^ 2 / (1 - β)) * (L_F * γ * sr * η) ^ 2 := fun ω => by
      have hconv := frobNormSq_add_le_convex hβ0 hβ1 (D t ω) (grad (run ω t).W - grad (run ω (t + 1)).W)
      have hstepW : (run ω (t + 1)).W = (run ω t).W - η • frobNormNS a b c k (run ω (t + 1)).M := by
        have hst : run ω (t + 1) = momNSStep grad a b c k β η (run ω t) (ξ t (run ω t).W (ω ⟨t, ht⟩)) := by
          simp only [run, stochMomNSRun, ht, dite_true]
        rw [hst]; rfl
      have hdiffG : frobNorm (grad (run ω t).W - grad (run ω (t + 1)).W) ≤ L_F * γ * sr * η := by
        calc frobNorm (grad (run ω t).W - grad (run ω (t + 1)).W)
            ≤ L_F * frobNorm ((run ω t).W - (run ω (t + 1)).W) := hlip _ _
          _ = L_F * (η * frobNorm (frobNormNS a b c k (run ω (t + 1)).M)) := by
              congr 1
              have : (run ω t).W - (run ω (t + 1)).W =
                  η • frobNormNS a b c k (run ω (t + 1)).M := by
                rw [hstepW]; ext i j; simp
              rw [this, frobNorm_smul, abs_of_nonneg hη.le]
          _ ≤ L_F * (η * (γ * sr)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcert t ω).2.1 hη.le) hLF
          _ = L_F * γ * sr * η := by ring
      have hsqG : frobNormSq (grad (run ω t).W - grad (run ω (t + 1)).W) ≤
          (L_F * γ * sr * η) ^ 2 := by
        unfold frobNormSq; rw [← frobNorm_sq]
        exact pow_le_pow_left₀ (frobNorm_nonneg _) hdiffG 2
      have hcoef : 0 ≤ β ^ 2 / (1 - β) := div_nonneg (sq_nonneg β) h1mβ.le
      exact hconv.trans (by nlinarith [mul_le_mul_of_nonneg_left hsqG hcoef])
    have hmain_exp : expProd p (fun ω => β ^ 2 * frobNormSq (U ω)) ≤
        β * d t + (β ^ 2 / (1 - β)) * (L_F * γ * sr * η) ^ 2 := by
      calc expProd p (fun ω => β ^ 2 * frobNormSq (U ω))
          ≤ expProd p (fun ω => β * frobNormSq (D t ω) +
              (β ^ 2 / (1 - β)) * (L_F * γ * sr * η) ^ 2) := expProd_mono hp0 hmain
        _ = β * d t + (β ^ 2 / (1 - β)) * (L_F * γ * sr * η) ^ 2 := by
            rw [expProd_add, expProd_mul_const, expProd_const hp1]
    dsimp only [d]
    rw [hexp, expProd_add, expProd_add, hcross]
    linarith
  have hdsum := sum_range_le_of_rec hT hβ0 hβ1
    (fun t _ => expProd_nonneg hp0 fun ω => frobNormSq_nonneg_o61 (D t ω)) hd0 hdrec
  have hdavg_sq : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, d t ≤
      β ^ 2 * frobNormSq (M₀ - grad W₀) / ((1 - β) * (T : ℝ)) +
      (1 - β) * σ ^ 2 + (β / (1 - β) * L_F * γ * sr * η) ^ 2 := by
    have hT_eq : 1 + ((T - 1 : ℕ) : ℝ) = (T : ℝ) := by
      have : 1 + (T - 1) = T := by omega
      exact_mod_cast this
    have htm1 : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Nat.sub_le T 1)
    have hnum :
        (β ^ 2 * frobNormSq (M₀ - grad W₀) + (1 - β) ^ 2 * σ ^ 2) +
          ((β ^ 2 / (1 - β)) * (L_F * γ * sr * η) ^ 2 + (1 - β) ^ 2 * σ ^ 2) * ((T - 1 : ℕ) : ℝ) ≤
        β ^ 2 * frobNormSq (M₀ - grad W₀) +
          (1 - β) ^ 2 * σ ^ 2 * (T : ℝ) +
          (β ^ 2 / (1 - β)) * (L_F * γ * sr * η) ^ 2 * (T : ℝ) := by
      have hnn : 0 ≤ (β ^ 2 / (1 - β)) * (L_F * γ * sr * η) ^ 2 := by positivity
      have hsig_eq : (1 - β) ^ 2 * σ ^ 2 + (1 - β) ^ 2 * σ ^ 2 * ((T - 1 : ℕ) : ℝ) =
          (1 - β) ^ 2 * σ ^ 2 * (T : ℝ) := by
        rw [← hT_eq]; ring
      nlinarith [hsig_eq, htm1, hnn]
    have h1 : ∑ t ∈ Finset.range T, d t ≤
        (β ^ 2 * frobNormSq (M₀ - grad W₀) + (1 - β) ^ 2 * σ ^ 2 * (T : ℝ) +
          (β ^ 2 / (1 - β)) * (L_F * γ * sr * η) ^ 2 * (T : ℝ)) / (1 - β) :=
      hdsum.trans (div_le_div_of_nonneg_right hnum h1mβ.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hT_pos.le)
    refine h2.trans_eq ?_
    field_simp [hT_pos.ne', h1mβ.ne']
  have hsqrt_add3 : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      Real.sqrt (x + y + z) ≤ Real.sqrt x + Real.sqrt y + Real.sqrt z := fun x y z hx hy hz => by
    have hsq : (Real.sqrt x + Real.sqrt y + Real.sqrt z) ^ 2 =
        x + y + z + 2 * (Real.sqrt x * Real.sqrt y + Real.sqrt x * Real.sqrt z +
          Real.sqrt y * Real.sqrt z) := by
      have hx' := Real.sq_sqrt hx
      have hy' := Real.sq_sqrt hy
      have hz' := Real.sq_sqrt hz
      linarith [show (Real.sqrt x + Real.sqrt y + Real.sqrt z) ^ 2 =
        Real.sqrt x ^ 2 + Real.sqrt y ^ 2 + Real.sqrt z ^ 2 +
        2 * (Real.sqrt x * Real.sqrt y + Real.sqrt x * Real.sqrt z +
          Real.sqrt y * Real.sqrt z) by ring]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by
      have hnn : 0 ≤ Real.sqrt x * Real.sqrt y + Real.sqrt x * Real.sqrt z +
          Real.sqrt y * Real.sqrt z := by positivity
      linarith⟩
  have hDavg : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (D t ω)) ≤ errB := by
    set avgD := (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (D t ω))
    have havgD_nn : 0 ≤ avgD := mul_nonneg (inv_nonneg.mpr hT_pos.le)
      (Finset.sum_nonneg fun t _ => expProd_nonneg hp0 fun ω => frobNorm_nonneg _)
    have hcs1 : avgD ^ 2 ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (expProd p (fun ω => frobNorm (D t ω))) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T)
        (fun _ => (1 : ℝ)) (fun t => expProd p (fun ω => frobNorm (D t ω)))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
      have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg (T : ℝ)⁻¹)
      have hlhs : ((T : ℝ)⁻¹) ^ 2 * (∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (D t ω))) ^ 2 =
          avgD ^ 2 := by dsimp only [avgD]; ring
      have hrhs : ((T : ℝ)⁻¹) ^ 2 * ((T : ℝ) * ∑ t ∈ Finset.range T,
            (expProd p (fun ω => frobNorm (D t ω))) ^ 2) =
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (expProd p (fun ω => frobNorm (D t ω))) ^ 2 := by
        field_simp [hT_pos.ne']
      linarith
    have hcs2 : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (expProd p (fun ω => frobNorm (D t ω))) ^ 2 ≤
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, d t := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (inv_nonneg.mpr hT_pos.le)
      have h := expProd_sq_le_sq hp0 hp1 (fun ω => frobNorm (D t ω))
      simpa only [frobNorm_sq, d] using h
    have hsq_le : avgD ≤ Real.sqrt ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, d t) :=
      (Real.le_sqrt havgD_nn (mul_nonneg (inv_nonneg.mpr hT_pos.le)
        (Finset.sum_nonneg fun t _ => expProd_nonneg hp0 fun ω => frobNormSq_nonneg_o61 _))).mpr
        (hcs1.trans hcs2)
    have ht1 : 0 ≤ β ^ 2 * frobNormSq (M₀ - grad W₀) / ((1 - β) * (T : ℝ)) := by
      exact div_nonneg (mul_nonneg (sq_nonneg β) (frobNormSq_nonneg_o61 _))
        (mul_nonneg h1mβ.le hT_pos.le)
    have ht2 : 0 ≤ (1 - β) * σ ^ 2 := by positivity
    have ht3 : 0 ≤ (β / (1 - β) * L_F * γ * sr * η) ^ 2 := sq_nonneg _
    have hs1 : Real.sqrt (β ^ 2 * frobNormSq (M₀ - grad W₀) / ((1 - β) * (T : ℝ))) =
        β * frobNorm (M₀ - grad W₀) / Real.sqrt ((1 - β) * (T : ℝ)) := by
      rw [Real.sqrt_div (mul_nonneg (sq_nonneg β) (frobNormSq_nonneg_o61 _)),
        Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ0, ← frobNorm]
    have hs2 : Real.sqrt ((1 - β) * σ ^ 2) = Real.sqrt (1 - β) * σ := by
      rw [Real.sqrt_mul h1mβ.le, Real.sqrt_sq hσ]
    have hs3 : Real.sqrt ((β / (1 - β) * L_F * γ * sr * η) ^ 2) =
        β / (1 - β) * L_F * γ * sr * η :=
      Real.sqrt_sq (by positivity)
    calc avgD
        ≤ Real.sqrt ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, d t) := hsq_le
      _ ≤ Real.sqrt (β ^ 2 * frobNormSq (M₀ - grad W₀) / ((1 - β) * (T : ℝ)) +
            (1 - β) * σ ^ 2 + (β / (1 - β) * L_F * γ * sr * η) ^ 2) :=
          Real.sqrt_le_sqrt hdavg_sq
      _ ≤ Real.sqrt (β ^ 2 * frobNormSq (M₀ - grad W₀) / ((1 - β) * (T : ℝ))) +
            Real.sqrt ((1 - β) * σ ^ 2) +
            Real.sqrt ((β / (1 - β) * L_F * γ * sr * η) ^ 2) :=
          hsqrt_add3 _ _ _ ht1 ht2 ht3
      _ = errB := by rw [hs1, hs2, hs3]
  have hstep : ∀ t < T, ∀ ω : Fin T → Ω,
      η * α * frobNorm (run ω (t + 1)).M ≤
        f (run ω t).W - f (run ω (t + 1)).W + (L_s / 2) * (η * γ) ^ 2 +
          η * γ * sr * frobNorm (D t ω) := fun t ht ω => by
    set X := frobNormNS a b c k (run ω (t + 1)).M
    have hW : (run ω (t + 1)).W = (run ω t).W - η • X := by
      have hst : run ω (t + 1) = momNSStep grad a b c k β η (run ω t) (ξ t (run ω t).W (ω ⟨t, ht⟩)) := by
        simp only [run, stochMomNSRun, ht, dite_true]
      dsimp only [X]; rw [hst]; rfl
    have hsm := hsmooth (run ω t).W X (hcert t ω).2.2
    rw [← hW] at hsm
    have hGeq : grad (run ω t).W = (run ω (t + 1)).M - D t ω := by
      dsimp only [D]; ext i j; simp
    have halign : α * frobNorm (run ω (t + 1)).M - γ * sr * frobNorm (D t ω) ≤
        frobInner (grad (run ω t).W) X := by
      rw [hGeq, frobInner_sub_left]
      have h1 := (hcert t ω).1
      have h2 := frobInner_le_frobNorm_mul (D t ω) X
      have h3 : frobNorm (D t ω) * frobNorm X ≤ frobNorm (D t ω) * (γ * sr) :=
        mul_le_mul_of_nonneg_left (hcert t ω).2.1 (frobNorm_nonneg _)
      linarith
    have hmul := mul_le_mul_of_nonneg_left halign hη.le
    linarith
  have htele_pw : ∀ ω : Fin T → Ω,
      η * α * ∑ t ∈ Finset.range T, frobNorm (run ω (t + 1)).M ≤
        Δ + (L_s / 2) * (η * γ) ^ 2 * (T : ℝ) +
          η * γ * sr * ∑ t ∈ Finset.range T, frobNorm (D t ω) := fun ω => by
    have hind : ∀ j ≤ T,
        η * α * ∑ t ∈ Finset.range j, frobNorm (run ω (t + 1)).M ≤
          f (run ω 0).W - f (run ω j).W + (L_s / 2) * (η * γ) ^ 2 * (j : ℝ) +
            η * γ * sr * ∑ t ∈ Finset.range j, frobNorm (D t ω) := fun j hj => by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
        linarith [ih (by omega), hstep j (by omega) ω]
    have h := hind T le_rfl
    have hf0 : f (run ω 0).W = f W₀ := rfl
    linarith [h, hΔ_ge, hf_lo (run ω T).W, hf0]
  have htele :
      η * α * ∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (run ω (t + 1)).M) ≤
        Δ + (L_s / 2) * (η * γ) ^ 2 * (T : ℝ) +
          η * γ * sr * ∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (D t ω)) := by
    have hm := expProd_mono hp0 htele_pw
    rw [expProd_mul_const, expProd_sum, expProd_add, expProd_const hp1,
      expProd_mul_const, expProd_sum] at hm
    exact hm
  have hMavg : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      expProd p (fun ω => frobNorm (run ω (t + 1)).M) ≤ momB := by
    have hηα : 0 < η * α * (T : ℝ) := by positivity
    have hdiv : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          expProd p (fun ω => frobNorm (run ω (t + 1)).M) ≤
        Δ / (α * η * (T : ℝ)) + (L_s * γ ^ 2 / (2 * α)) * η +
          (γ * sr / α) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            expProd p (fun ω => frobNorm (D t ω))) := by
      have hmul := mul_le_mul_of_nonneg_left htele (inv_nonneg.mpr hηα.le)
      have hlhs : (η * α * (T : ℝ))⁻¹ *
          (η * α * ∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (run ω (t + 1)).M)) =
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (run ω (t + 1)).M) := by
        field_simp [hη.ne', hα.ne', hT_pos.ne']
      have hrhs : (η * α * (T : ℝ))⁻¹ *
          (Δ + (L_s / 2) * (η * γ) ^ 2 * (T : ℝ) +
            η * γ * sr * ∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (D t ω))) =
          Δ / (α * η * (T : ℝ)) + (L_s * γ ^ 2 / (2 * α)) * η +
            (γ * sr / α) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
              expProd p (fun ω => frobNorm (D t ω))) := by
        field_simp [hη.ne', hα.ne', hT_pos.ne']
      linarith
    have hscale : 0 ≤ γ * sr / α := by positivity
    exact hdiv.trans (by dsimp only [momB]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hDavg hscale))
  have hGavg : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      expProd p (fun ω => frobNorm (grad (run ω t).W)) ≤ momB + errB := by
    have hpw : ∀ t ∈ Finset.range T,
        expProd p (fun ω => frobNorm (grad (run ω t).W)) ≤
          expProd p (fun ω => frobNorm (run ω (t + 1)).M) +
          expProd p (fun ω => frobNorm (D t ω)) := fun t _ => by
      have h := expProd_mono hp0 fun ω => show frobNorm (grad (run ω t).W) ≤
          frobNorm (run ω (t + 1)).M + frobNorm (D t ω) by
        have heq : grad (run ω t).W = (run ω (t + 1)).M - D t ω := by
          dsimp only [D]; ext i j; simp
        rw [heq]; exact frobNorm_sub_le_o61 _ _
      rwa [expProd_add] at h
    have hsum : ∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (grad (run ω t).W)) ≤
        ∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (run ω (t + 1)).M) +
        ∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (D t ω)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hpw
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hT_pos.le)
    linarith [mul_add (T : ℝ)⁻¹
      (∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (run ω (t + 1)).M))
      (∑ t ∈ Finset.range T, expProd p (fun ω => frobNorm (D t ω)))]
  exact ⟨hMavg, hGavg, exists_lt_le_of_avg_le hT hGavg⟩

/-- **O61 Theorem 2b (`stochMomNS_tuned_rate`)**: Single-loop **`O(T^{-1/4})`** expected
stationarity rate for stochastic EMA-momentum finite-`NS_k` `Muon` using the explicit closed-form
schedule `s = √(√T) = T^{1/4}`, `β = 1 - s^{-2} = 1 - T^{-1/2}`, `η = s^{-3} = T^{-3/4}`
(valid for ALL `T ≥ 1`, ALL `m, n, k : ℕ`). -/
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
      C / (T : ℝ) ^ ((1 : ℝ) / 4)) := by
  intro s β η run sr C
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hs2 : s ^ 2 = Real.sqrt (T : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = (T : ℝ) := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = Real.sqrt (T : ℝ) ^ 2 := by rw [hs2]
      _ = (T : ℝ) := Real.sq_sqrt hT_pos.le
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hT_pos)
  have hs_ge1 : 1 ≤ s := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := by simp
        _ ≤ Real.sqrt (T : ℝ) := Real.sqrt_le_sqrt hT_ge1
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (Real.sqrt (T : ℝ)) := Real.sqrt_le_sqrt h1
  have hs_rpow : s = (T : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← hs4, ← Real.rpow_natCast s 4, ← Real.rpow_mul hs_pos.le]
    norm_num
  have h1mβ : 1 - β = (s ^ 2)⁻¹ := by dsimp only [β]; ring
  have hβ0 : 0 ≤ β := by
    dsimp only [β]
    have : (s ^ 2)⁻¹ ≤ 1 := by
      exact inv_le_one_of_one_le₀ (by nlinarith)
    linarith
  have hβ1 : β < 1 := by
    dsimp only [β]; linarith [inv_pos.mpr (sq_pos_of_pos hs_pos)]
  have hη_pos : 0 < η := inv_pos.mpr (pow_pos hs_pos 3)
  have hbase := stochMomNS_stationarity_rate hT hp0 hp1 hα hγ hband hβ0 hβ1 hη_pos hLs hLF hσ
    f grad ξ W₀ M₀ hΔ_ge hf_lo hsmooth hlip hξ_zero hξ_var
  have hΔ_term : Δ / (α * η * (T : ℝ)) = (Δ / α) / s := by
    dsimp only [η]; rw [← hs4]; field_simp [hα.ne', hs_pos.ne']
  have hη_le : η ≤ s⁻¹ := by
    dsimp only [η]
    exact inv_anti₀ hs_pos (by nlinarith [sq_nonneg s])
  have hLs_term : (L_s * γ ^ 2 / (2 * α)) * η ≤ (L_s * γ ^ 2 / (2 * α)) / s := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hη_le (by positivity)
  have ht_init : β * frobNorm (M₀ - grad W₀) / Real.sqrt ((1 - β) * (T : ℝ)) ≤
      frobNorm (M₀ - grad W₀) / s := by
    have hsq : Real.sqrt ((1 - β) * (T : ℝ)) = s := by
      rw [h1mβ, ← hs4]
      have : (s ^ 2)⁻¹ * s ^ 4 = s ^ 2 := by field_simp [hs_pos.ne']
      rw [this, Real.sqrt_sq hs_pos.le]
    rw [hsq]
    exact div_le_div_of_nonneg_right
      (by nlinarith [frobNorm_nonneg (M₀ - grad W₀)]) hs_pos.le
  have ht_sig : Real.sqrt (1 - β) * σ = σ / s := by
    rw [h1mβ, show (s ^ 2)⁻¹ = (s⁻¹) ^ 2 by ring, Real.sqrt_sq (inv_nonneg.mpr hs_pos.le),
      div_eq_mul_inv, mul_comm]
  have ht_lip : (β / (1 - β)) * L_F * γ * sr * η ≤ L_F * γ * sr / s := by
    have hrat : (β / (1 - β)) * η ≤ s⁻¹ := by
      rw [h1mβ]; dsimp only [η]
      have heq : β / (s ^ 2)⁻¹ * (s ^ 3)⁻¹ = β / s := by field_simp [hs_pos.ne']
      rw [heq, div_le_iff₀ hs_pos]
      have : s⁻¹ * s = 1 := inv_mul_cancel₀ hs_pos.ne'
      linarith
    have hnn : 0 ≤ L_F * γ * sr := by positivity
    calc (β / (1 - β)) * L_F * γ * sr * η
        = L_F * γ * sr * ((β / (1 - β)) * η) := by ring
      _ ≤ L_F * γ * sr * s⁻¹ := mul_le_mul_of_nonneg_left hrat hnn
      _ = L_F * γ * sr / s := (div_eq_mul_inv _ _).symm
  have hbound :
      (Δ / (α * η * (T : ℝ)) + (L_s * γ ^ 2 / (2 * α)) * η +
        (γ * sr / α) * (β * frobNorm (M₀ - grad W₀) / Real.sqrt ((1 - β) * (T : ℝ)) +
          Real.sqrt (1 - β) * σ + (β / (1 - β)) * L_F * γ * sr * η)) +
      (β * frobNorm (M₀ - grad W₀) / Real.sqrt ((1 - β) * (T : ℝ)) +
        Real.sqrt (1 - β) * σ + (β / (1 - β)) * L_F * γ * sr * η) ≤ C / s := by
    have hscale_nn : 0 ≤ 1 + γ * sr / α := by positivity
    have hsum_err :
        β * frobNorm (M₀ - grad W₀) / Real.sqrt ((1 - β) * (T : ℝ)) +
          Real.sqrt (1 - β) * σ + (β / (1 - β)) * L_F * γ * sr * η ≤
        (L_F * γ * sr + frobNorm (M₀ - grad W₀) + σ) / s := by
      have : (L_F * γ * sr + frobNorm (M₀ - grad W₀) + σ) / s =
          L_F * γ * sr / s + frobNorm (M₀ - grad W₀) / s + σ / s := by
        field_simp [hs_pos.ne']
      linarith [ht_init, ht_sig, ht_lip, this]
    have hC_split : C / s = (Δ / α) / s + (L_s * γ ^ 2 / (2 * α)) / s +
        (1 + γ * sr / α) * ((L_F * γ * sr + frobNorm (M₀ - grad W₀) + σ) / s) := by
      dsimp only [C]; field_simp [hs_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hsum_err hscale_nn, hΔ_term, hLs_term, hC_split]
  rw [← hs_rpow]
  have havg := hbase.2.1.trans hbound
  exact ⟨havg, exists_lt_le_of_avg_le hT havg⟩

/-- Unconditional cubic `NS_k` instantiation of `stochMomNS_tuned_rate` (`α = 1, γ = 1`,
ALL `m, n, k : ℕ`, ALL `T ≥ 1`). -/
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
      C / (T : ℝ) ^ ((1 : ℝ) / 4)) := by
  have h := stochMomNS_tuned_rate (a := 3 / 2) (b := -1 / 2) (c := 0) (k := k)
    (α := 1) (γ := 1) hT hp0 hp1 (by norm_num) (by norm_num)
    (fun s h0 h1 => by
      have hc := nsCubic_ratio_and_band h0 h1 k
      have heq : nsCubic = nsScalar (3 / 2) (-1 / 2) 0 := rfl
      rw [heq] at hc
      exact ⟨by linarith, hc.2⟩)
    hLs hLF hσ f grad ξ W₀ M₀ hΔ_ge hf_lo
    (fun W X hX => by simpa only [mul_one] using hsmooth W X hX)
    hlip hξ_zero hξ_var
  simpa only [div_one, one_pow, mul_one, one_mul] using h

/-- Unconditional Keller Jordan quintic `NS_k` instantiation of `stochMomNS_tuned_rate`
(`α = 17/25, γ = 121/100`, ALL `m, n, k : ℕ` including `k = 5`, ALL `T ≥ 1`, zero `σ_min` floor). -/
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
      C / (T : ℝ) ^ ((1 : ℝ) / 4)) :=
  stochMomNS_tuned_rate (a := 6889 / 2000) (b := -191 / 40) (c := 4063 / 2000) (k := k)
    (α := 17 / 25) (γ := 121 / 100) hT hp0 hp1 (by norm_num) (by norm_num)
    (fun _ h0 h1 => nsJordan_ratio_and_band h0 h1 k)
    hLs hLF hσ f grad ξ W₀ M₀ hΔ_ge hf_lo hsmooth hlip hξ_zero hξ_var

set_option maxHeartbeats 400000 in
/-- Frobenius-smooth corollary: removes the separate `L_s` hypothesis by setting `L_s = L_F * min m n`. -/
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
      C / (T : ℝ) ^ ((1 : ℝ) / 4)) :=
  stochMomNS_tuned_rate (m := m) (n := n) (k := k) (T := T)
    (a := a) (b := b) (c := c) (α := α) (γ := γ)
    (L_s := L_F * (min m n : ℝ)) (L_F := L_F) (σ := σ) (Δ := Δ) (fStar := fStar)
    hT hp0 hp1 hα hγ hband (mul_nonneg hLF (by positivity)) hLF hσ
    f grad ξ W₀ M₀ hΔ_ge hf_lo
    (fun W X hX => frobSmooth_implies_specSmooth (m := m) (n := n) (γ := γ) (L_F := L_F)
      (η := ((Real.sqrt (Real.sqrt (T : ℝ))) ^ 3)⁻¹) f grad hLF hfrob_smooth W X hX)
    hlip hξ_zero hξ_var

/-! ### 5. Sharp `β = 0` Stochastic Non-Convergence Counterexample -/

/-- Asymmetric zero-mean probability weights `[3/4, 1/4]`. -/
noncomputable def asymNoiseProb : Fin 2 → ℝ := ![3 / 4, 1 / 4]

/-- Asymmetric noise matrix oracle `ξ(0) = +1`, `ξ(1) = -3` (mean `0`, variance `3`). -/
def asymNoiseMat (_t : ℕ) (_W : Matrix (Fin 1) (Fin 1) ℝ) (j : Fin 2) :
    Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ => if j = 0 then 1 else -3

lemma asymNoise_props :
    (∀ j, 0 ≤ asymNoiseProb j) ∧
    (∑ j : Fin 2, asymNoiseProb j = 1) ∧
    (∀ t W, ∑ j : Fin 2, asymNoiseProb j • asymNoiseMat t W j = 0) ∧
    (∀ t W, ∑ j : Fin 2, asymNoiseProb j * frobNormSq (asymNoiseMat t W j) ≤ (Real.sqrt 3) ^ 2) := by
  refine ⟨fun j => by fin_cases j <;> norm_num [asymNoiseProb],
    by simp [Fin.sum_univ_two, asymNoiseProb]; norm_num,
    fun t W => by
      ext i j; fin_cases i; fin_cases j
      simp [Fin.sum_univ_two, asymNoiseProb, asymNoiseMat]; norm_num,
    fun t W => by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      simp [Fin.sum_univ_two, asymNoiseProb, asymNoiseMat, frobNormSq_eq_sum]; norm_num⟩

private lemma zeroMom_step_entry (a b c : ℝ) (k : ℕ) (η : ℝ) (x : ℝ) (j : Fin 2) :
    (momNSStep (fun W : Matrix (Fin 1) (Fin 1) ℝ => W) a b c k 0 η
      ⟨Matrix.of (fun _ _ => x), 0⟩ (asymNoiseMat 0 0 j)).W 0 0 =
      x - η * (if (x + (if j = 0 then 1 else -3)) = 0 then 0
        else if 0 < x + (if j = 0 then 1 else -3) then (nsScalar a b c)^[k] 1
        else -(nsScalar a b c)^[k] 1) := by
  set M1 : Matrix (Fin 1) (Fin 1) ℝ :=
    (0 : ℝ) • (0 : Matrix (Fin 1) (Fin 1) ℝ) +
      (1 - (0 : ℝ)) • (Matrix.of (fun _ _ => x) + asymNoiseMat 0 0 j)
  have hM : M1 0 0 = x + (if j = 0 then 1 else -3) := by
    simp [M1, asymNoiseMat]
  change x - η * frobNormNS a b c k M1 0 0 = _
  rw [frobNormNS_one_by_one, hM]

private lemma zeroMom_lyap_one_step {ηe : ℝ} (hηe : 0 < ηe) (x : ℝ) :
    let V := fun u : ℝ => (2 : ℝ) ^ ((u + 1) / ηe)
    let step := fun j : Fin 2 =>
      let u := x + (if j = 0 then (1 : ℝ) else -3)
      x - ηe * (if u = 0 then 0 else if 0 < u then 1 else -1)
    (3 / 4 : ℝ) * V (step 0) + (1 / 4 : ℝ) * V (step 1) ≤ (7 / 8 : ℝ) * V x + 2 := by
  intro V step
  have hV_pos : 0 < V x := Real.rpow_pos_of_pos (by norm_num) _
  have hV_sub : V (x - ηe) = V x / 2 := by
    dsimp only [V]
    have hexp : (x - ηe + 1) / ηe = (x + 1) / ηe + (-1) := by field_simp [hηe.ne']; ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]; ring
  have hV_add : V (x + ηe) = 2 * V x := by
    dsimp only [V]
    have hexp : (x + ηe + 1) / ηe = (x + 1) / ηe + 1 := by field_simp [hηe.ne']; ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
  have hV_mono : ∀ u₁ u₂ : ℝ, u₁ ≤ u₂ → V u₁ ≤ V u₂ := fun u₁ u₂ hu =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (div_le_div_of_nonneg_right (by linarith) hηe.le)
  have hV_neg1_add : V (-1 + ηe) = 2 := by
    dsimp only [V]
    have : (-1 + ηe + 1) / ηe = 1 := by field_simp [hηe.ne']; ring
    rw [this, Real.rpow_one]
  have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
  by_cases hx1 : x < -1
  · have hs0 : step 0 = x + ηe := by
      dsimp only [step]; simp only [↓reduceIte, show x + 1 ≠ 0 by linarith,
        show ¬(0 < x + 1) by linarith]; ring
    have hs1 : step 1 = x + ηe := by
      dsimp only [step]; simp only [h1ne0, ↓reduceIte,
        show x + -3 ≠ 0 by linarith, show ¬(0 < x + -3) by linarith]; ring
    rw [hs0, hs1]
    have hle : V (x + ηe) ≤ 2 := by
      rw [← hV_neg1_add]; exact hV_mono _ _ (by linarith)
    linarith
  · push_neg at hx1
    by_cases hx1e : x = -1
    · have hs0 : step 0 = -1 := by
        dsimp only [step]; subst hx1e; norm_num
      have hs1 : step 1 = -1 + ηe := by
        dsimp only [step]; subst hx1e; simp only [h1ne0, ↓reduceIte]; norm_num
      rw [hs0, hs1, hV_neg1_add]
      have hV1 : V (-1) = 1 := by dsimp only [V]; norm_num
      rw [hV1]; linarith
    · have hx1_gt : -1 < x := lt_of_le_of_ne hx1 (Ne.symm hx1e)
      by_cases hx3 : x < 3
      · have hs0 : step 0 = x - ηe := by
          dsimp only [step]; simp only [↓reduceIte, show x + 1 ≠ 0 by linarith,
            show 0 < x + 1 by linarith]; ring
        have hs1 : step 1 = x + ηe := by
          dsimp only [step]; simp only [h1ne0, ↓reduceIte,
            show x + -3 ≠ 0 by linarith, show ¬(0 < x + -3) by linarith]; ring
        rw [hs0, hs1, hV_sub, hV_add]; linarith
      · push_neg at hx3
        by_cases hx3e : x = 3
        · have hs0 : step 0 = x - ηe := by
            dsimp only [step]; subst hx3e; norm_num
          have hs1 : step 1 = x := by
            dsimp only [step]; subst hx3e; simp only [h1ne0, ↓reduceIte]; norm_num
          rw [hs0, hs1, hV_sub]; linarith
        · have hx3_gt : 3 < x := lt_of_le_of_ne hx3 (Ne.symm hx3e)
          have hs0 : step 0 = x - ηe := by
            dsimp only [step]; simp only [↓reduceIte, show x + 1 ≠ 0 by linarith,
              show 0 < x + 1 by linarith]; ring
          have hs1 : step 1 = x - ηe := by
            dsimp only [step]; simp only [h1ne0, ↓reduceIte,
              show x + -3 ≠ 0 by linarith, show 0 < x + -3 by linarith]; ring
          rw [hs0, hs1, hV_sub]; linarith

/-- Exponential Lyapunov bound for zero-momentum (`β = 0`) finite-`NS_k` on `f(W) = (1/2) ‖W‖_F²`
under asymmetric zero-mean noise `p = ![3/4, 1/4], ξ = ![1, -3]`. -/
theorem zeroMom_ns_lyapunov_bound {T : ℕ} {a b c : ℝ} {k : ℕ} {η x₀ : ℝ}
    (hck : 0 < (nsScalar a b c)^[k] 1) (hη : 0 < η) :
    let ηe := (nsScalar a b c)^[k] 1 * η
    let run := stochMomNSRun (T := T) (fun W : Matrix (Fin 1) (Fin 1) ℝ => W) asymNoiseMat
      a b c k 0 η (fun _ _ => x₀) 0
    ∀ t ≤ T,
      expProd asymNoiseProb (fun ω => (2 : ℝ) ^ (((run ω t).W 0 0 + 1) / ηe)) ≤
        (7 / 8 : ℝ) ^ t * (2 : ℝ) ^ ((x₀ + 1) / ηe) + 16 := by
  intro ηe run t ht
  have hp0 := asymNoise_props.1
  have hp1 := asymNoise_props.2.1
  have hηe : 0 < ηe := mul_pos hck hη
  induction t with
  | zero =>
    simp only [pow_zero, one_mul, run, stochMomNSRun]
    rw [expProd_const hp1]; linarith
  | succ t ih =>
    have htT : t < T := Nat.lt_of_succ_le ht
    let tf : Fin T := ⟨t, htT⟩
    let B : (Fin T → Fin 2) → Fin 2 → ℝ := fun ω j =>
      (2 : ℝ) ^ (((momNSStep (fun W : Matrix (Fin 1) (Fin 1) ℝ => W) a b c k 0 η
        ⟨Matrix.of (fun _ _ => (run ω t).W 0 0), 0⟩ (asymNoiseMat 0 0 j)).W 0 0 + 1) / ηe) -
      (7 / 8 : ℝ) * (2 : ℝ) ^ (((run ω t).W 0 0 + 1) / ηe) - 2
    have hB_ind : ∀ ω j j', B (Function.update ω tf j) j' = B ω j' := fun ω j j' => by
      have hst : run (Function.update ω tf j) t = run ω t :=
        stochMomNSRun_update_of_le (fun W : Matrix (Fin 1) (Fin 1) ℝ => W) asymNoiseMat
          a b c k 0 η (fun _ _ => x₀) 0 ω tf j t le_rfl
      simp only [B, hst]
    have hB_le : ∀ ω, ∑ j : Fin 2, asymNoiseProb j * B ω j ≤ 0 := fun ω => by
      set x := (run ω t).W 0 0
      have hstep_eq : ∀ j : Fin 2,
          (momNSStep (fun W : Matrix (Fin 1) (Fin 1) ℝ => W) a b c k 0 η
            ⟨Matrix.of (fun _ _ => x), 0⟩ (asymNoiseMat 0 0 j)).W 0 0 =
          x - ηe * (if (x + (if j = 0 then (1 : ℝ) else -3)) = 0 then 0
            else if 0 < x + (if j = 0 then 1 else -3) then 1 else -1) := fun j => by
        rw [zeroMom_step_entry]
        dsimp only [ηe]; split_ifs <;> ring
      have hl := zeroMom_lyap_one_step hηe x
      dsimp only at hl
      have h0 := hstep_eq 0
      have h1 := hstep_eq 1
      have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
      have hs0 : (if (0 : Fin 2) = 0 then (1 : ℝ) else -3) = 1 := rfl
      have hs1 : (if (1 : Fin 2) = 0 then (1 : ℝ) else -3) = -3 := by
        simp only [h1ne0, ↓reduceIte]
      rw [hs0] at h0; rw [hs1] at h1
      simp only [↓reduceIte, h1ne0] at hl
      simp only [Fin.sum_univ_two, asymNoiseProb, Matrix.cons_val_zero, Matrix.cons_val_one, B]
      rw [show (run ω t).W 0 0 = x from rfl, h0, h1]
      linarith [hl]
    have hcond := expProd_cond_le hp0 hp1 tf B hB_ind hB_le
    have hstep_id : ∀ ω : Fin T → Fin 2,
        (run ω (t + 1)).W 0 0 =
          (momNSStep (fun W : Matrix (Fin 1) (Fin 1) ℝ => W) a b c k 0 η
            ⟨Matrix.of (fun _ _ => (run ω t).W 0 0), 0⟩ (asymNoiseMat 0 0 (ω tf))).W 0 0 := fun ω => by
      have hW_eq : (run ω t).W = Matrix.of (fun _ _ => (run ω t).W 0 0) := by
        ext i j; fin_cases i; fin_cases j; rfl
      have hstep1 : run ω (t + 1) = momNSStep (fun W : Matrix (Fin 1) (Fin 1) ℝ => W)
          a b c k 0 η (run ω t) (asymNoiseMat t (run ω t).W (ω tf)) := by
        simp only [run, stochMomNSRun, htT, dite_true, tf]
      rw [hstep1]
      dsimp only [momNSStep]
      have hnoise : asymNoiseMat t (run ω t).W (ω tf) = asymNoiseMat 0 0 (ω tf) := rfl
      rw [hnoise]
      conv_lhs => rw [hW_eq]
      simp only [zero_smul, zero_add]
    have hB_exp : expProd asymNoiseProb (fun ω => B ω (ω tf)) =
        expProd asymNoiseProb (fun ω => (2 : ℝ) ^ (((run ω (t + 1)).W 0 0 + 1) / ηe)) -
        (7 / 8 : ℝ) * expProd asymNoiseProb (fun ω => (2 : ℝ) ^ (((run ω t).W 0 0 + 1) / ηe)) -
        2 := by
      have hfun : (fun ω => B ω (ω tf)) = fun ω =>
          ((2 : ℝ) ^ (((run ω (t + 1)).W 0 0 + 1) / ηe) -
            (7 / 8 : ℝ) * (2 : ℝ) ^ (((run ω t).W 0 0 + 1) / ηe)) - 2 := by
        funext ω; dsimp only [B]; rw [← hstep_id ω]
      rw [hfun, expProd_sub, expProd_sub, expProd_mul_const, expProd_const hp1]
    have hprev := ih htT.le
    rw [pow_succ']
    linarith

/-- **O61 Theorem 3 (`zeroMom_ns_persistent_bias`)**: Starting from the exact global optimum `W₀ = 0`
on `f(W) = (1/2) ‖W‖_F²` with asymmetric zero-mean variance-`3` noise `p = ![3/4, 1/4]`,
`ξ = ![1, -3]`, zero-momentum (`β = 0`) finite-`NS_k` suffers persistent bias `𝔼[‖G_t‖_F] ≥ 7/16`
and `𝔼[f(W_t)] ≥ 7/64` for ALL `k : ℕ` (with `c_k = φ_k(1) > 0`), ALL `0 < c_k η ≤ 1/16`, and ALL
`t ≥ 8 / (c_k η)`! -/
theorem zeroMom_ns_persistent_bias {T t : ℕ} {a b c : ℝ} {k : ℕ} {η : ℝ}
    (hck : 0 < (nsScalar a b c)^[k] 1) (hη : 0 < η)
    (hη_small : (nsScalar a b c)^[k] 1 * η ≤ 1 / 16)
    (ht_lo : 8 / ((nsScalar a b c)^[k] 1 * η) ≤ (t : ℝ)) (ht_hi : t ≤ T) :
    let run := stochMomNSRun (T := T) (fun W : Matrix (Fin 1) (Fin 1) ℝ => W) asymNoiseMat
      a b c k 0 η 0 0
    ((7 : ℝ) / 16 ≤ expProd asymNoiseProb (fun ω => frobNorm (run ω t).W)) ∧
    ((7 : ℝ) / 64 ≤ expProd asymNoiseProb (fun ω => (1 / 2 : ℝ) * frobNormSq (run ω t).W)) := by
  intro run
  set ηe := (nsScalar a b c)^[k] 1 * η
  have hηe : 0 < ηe := mul_pos hck hη
  have hp0 := asymNoise_props.1
  have hp1 := asymNoise_props.2.1
  have hlyap := zeroMom_ns_lyapunov_bound (T := T) (x₀ := 0) hck hη t ht_hi
  have hinit_le : (7 / 8 : ℝ) ^ t * (2 : ℝ) ^ (((0 : ℝ) + 1) / ηe) ≤ 1 := by
    have hpow1 : (7 / 8 : ℝ) ^ t ≤ ((7 / 8 : ℝ) ^ 8) ^ (1 / ηe) := by
      rw [← Real.rpow_natCast (7 / 8 : ℝ) t, ← Real.rpow_natCast (7 / 8 : ℝ) 8,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7 / 8)]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 7 / 8) (by norm_num)
        (by simpa [div_eq_mul_inv] using ht_lo)
    have h2 : (2 : ℝ) ^ (((0 : ℝ) + 1) / ηe) = (2 : ℝ) ^ (1 / ηe) := by norm_num
    rw [h2]
    calc (7 / 8 : ℝ) ^ t * (2 : ℝ) ^ (1 / ηe)
        ≤ ((7 / 8 : ℝ) ^ 8) ^ (1 / ηe) * (2 : ℝ) ^ (1 / ηe) :=
          mul_le_mul_of_nonneg_right hpow1 (Real.rpow_nonneg (by norm_num) _)
      _ = ((7 / 8 : ℝ) ^ 8 * 2) ^ (1 / ηe) :=
          (Real.mul_rpow (by norm_num) (by norm_num)).symm
      _ ≤ (1 : ℝ) ^ (1 / ηe) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
      _ = 1 := Real.one_rpow _
  have hV_le : expProd asymNoiseProb (fun ω => (2 : ℝ) ^ (((run ω t).W 0 0 + 1) / ηe)) ≤ 17 := by
    have hrun_eq : run = stochMomNSRun (fun W : Matrix (Fin 1) (Fin 1) ℝ => W) asymNoiseMat
        a b c k 0 η (fun _ _ => 0) 0 := rfl
    rw [hrun_eq]; linarith [hlyap, hinit_le]
  have hpw_grad : ∀ ω : Fin T → Fin 2,
      (1 / 2 : ℝ) - (1 / 512 : ℝ) * (2 : ℝ) ^ (((run ω t).W 0 0 + 1) / ηe) ≤
        frobNorm (run ω t).W := fun ω => by
    set x := (run ω t).W 0 0
    have hfn : frobNorm (run ω t).W = |x| := by
      unfold frobNorm; rw [frobInner_eq_sum]
      simp [Fintype.sum_prod_type, Real.sqrt_mul_self_eq_abs, x]
    rw [hfn]
    by_cases hx : x ≤ -1 / 2
    · have habs : (1 / 2 : ℝ) ≤ |x| := by rw [abs_of_neg (by linarith)]; linarith
      have hv : 0 ≤ (2 : ℝ) ^ ((x + 1) / ηe) := Real.rpow_nonneg (by norm_num) _
      linarith
    · have hexp : (8 : ℝ) ≤ (x + 1) / ηe := by
        rw [le_div_iff₀ hηe]; linarith
      have hv : (256 : ℝ) ≤ (2 : ℝ) ^ ((x + 1) / ηe) := by
        calc (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ ((x + 1) / ηe) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      linarith [abs_nonneg x]
  have hpw_loss : ∀ ω : Fin T → Fin 2,
      (1 / 8 : ℝ) - (1 / 2048 : ℝ) * (2 : ℝ) ^ (((run ω t).W 0 0 + 1) / ηe) ≤
        (1 / 2 : ℝ) * frobNormSq (run ω t).W := fun ω => by
    set x := (run ω t).W 0 0
    have hfs : frobNormSq (run ω t).W = x ^ 2 := by
      rw [frobNormSq_eq_sum]; simp [x]
    rw [hfs]
    by_cases hx : x ≤ -1 / 2
    · have hv : 0 ≤ (2 : ℝ) ^ ((x + 1) / ηe) := Real.rpow_nonneg (by norm_num) _
      nlinarith
    · have hexp : (8 : ℝ) ≤ (x + 1) / ηe := by
        rw [le_div_iff₀ hηe]; linarith
      have hv : (256 : ℝ) ≤ (2 : ℝ) ^ ((x + 1) / ηe) := by
        calc (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ ((x + 1) / ηe) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      nlinarith [sq_nonneg x]
  constructor
  · have hm := expProd_mono hp0 hpw_grad
    rw [expProd_sub, expProd_const hp1, expProd_mul_const] at hm
    linarith
  · have hm := expProd_mono hp0 hpw_loss
    rw [expProd_sub, expProd_const hp1, expProd_mul_const] at hm
    linarith

/-! ### 6. Concrete Separation & Non-Commuting `2×2` Witnesses -/

/-- **O61 Witness 1 (`o61_momentum_vs_zeroMom_separation_witness`)**:
On the **exact same** `1`-smooth strictly convex quadratic `f(W) = (1/2) ‖W‖_F²` from `W₀ = M₀ = 0`
under asymmetric zero-mean variance-`3` noise `p = ![3/4, 1/4], ξ = ![1, -3]`:
1. **Cubic `NS_k` (ALL `k : ℕ`, `T = 2^20`, `s = 32`, `η = 2^{-15}`)**:
   - Momentum (`β = 1 - 2^{-10}`): avg `𝔼[‖G_t‖_F] ≤ 3/16` (and `∃ t < T, 𝔼[‖G_t‖_F] ≤ 3/16`);
   - Zero-momentum (`β = 0`): for ALL `t ≥ T/4 = 2^18`, `𝔼[‖G_t‖_F] ≥ 7/16` & `𝔼[f(W_t)] ≥ 7/64`,
     and avg `𝔼[‖G_t‖_F] ≥ 21/64 > 3/16`!
2. **Keller Jordan `NS_5` (`T = 2^24`, `s = 64`, `η = 2^{-18}`)**:
   - Momentum (`β = 1 - 2^{-12}`): avg `𝔼[‖G_t‖_F] ≤ 5/32`;
   - Zero-momentum (`β = 0`): for ALL `t ≥ T/4 = 2^22`, `𝔼[‖G_t‖_F] ≥ 7/16` & `𝔼[f(W_t)] ≥ 7/64`,
     and avg `𝔼[‖G_t‖_F] ≥ 21/64 > 5/32`! -/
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
      (T2 : ℝ)⁻¹ * ∑ t ∈ Finset.range T2, expProd asymNoiseProb (fun ω => frobNorm (grad (runJ_0 ω t).W))) := by
  intro f grad T1 T2 runC_m runC_0 runJ_m runJ_0
  have hp := asymNoise_props
  have hfs : ∀ W δ : Matrix (Fin 1) (Fin 1) ℝ,
      f (W + δ) ≤ f W + frobInner (grad W) δ + ((1 : ℝ) / 2) * frobNormSq δ := fun W δ => by
    dsimp only [f, grad]; rw [frobNormSq_add_eq]; linarith
  have hlip : ∀ W₁ W₂ : Matrix (Fin 1) (Fin 1) ℝ,
      frobNorm (grad W₁ - grad W₂) ≤ 1 * frobNorm (W₁ - W₂) := fun _ _ => by simp [grad]
  have hf_lo : ∀ W : Matrix (Fin 1) (Fin 1) ℝ, (0 : ℝ) ≤ f W := fun W => by
    dsimp only [f]; linarith [frobNormSq_nonneg_o61 W]
  have hΔ : f 0 - 0 ≤ 0 := by dsimp only [f]; rw [frobNormSq_eq_sum]; norm_num
  have hsqrt3_lt : Real.sqrt 3 < 174 / 100 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  -- Part 1: Cubic `NS_k` at `T1 = 2^20`, `s = 32`
  have hs1 : Real.sqrt (Real.sqrt (T1 : ℝ)) = 32 := by
    have h1 : Real.sqrt (T1 : ℝ) = 1024 := by
      dsimp only [T1]
      exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [h1]
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hC_mom :
      (T1 : ℝ)⁻¹ * ∑ t ∈ Finset.range T1, expProd asymNoiseProb (fun ω => frobNorm (grad (runC_m ω t).W)) ≤
        3 / 16 := by
    have h := stochMomNS_cubic_tuned_rate (m := 1) (n := 1) (k := k) (T := T1) (by dsimp only [T1]; norm_num)
      hp.1 hp.2.1 (L_s := 1) (L_F := 1) (σ := Real.sqrt 3) (Δ := 0) (fStar := 0)
      (by norm_num) (by norm_num) (Real.sqrt_nonneg _) f grad asymNoiseMat 0 0 hΔ hf_lo
      (fun W X hX => by
        have := frobSmooth_implies_specSmooth (η := (Real.sqrt (Real.sqrt (T1 : ℝ)) ^ 3)⁻¹)
          f grad (by norm_num) hfs W X hX
        simpa only [min_self, Nat.cast_one, mul_one] using this)
      hlip (fun t _ W => hp.2.2.1 t W) (fun t _ W => hp.2.2.2 t W)
    have h1 := h.1
    rw [hs1] at h1
    have hrpow : (T1 : ℝ) ^ ((1 : ℝ) / 4) = 32 := by
      have : (T1 : ℝ) = (32 : ℝ) ^ (4 : ℕ) := by dsimp only [T1]; norm_num
      rw [this, ← Real.rpow_natCast (32 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 32)]
      norm_num
    rw [hrpow] at h1
    have hb1 : (1 - ((32 : ℝ) ^ 2)⁻¹) = 1 - (1024 : ℝ)⁻¹ := by norm_num
    have he1 : ((32 : ℝ) ^ 3)⁻¹ = (32768 : ℝ)⁻¹ := by norm_num
    rw [hb1, he1] at h1
    have hconst : (0 + 1 / 2 + (1 + Real.sqrt (min ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ))) *
        (1 * Real.sqrt (min ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ)) + frobNorm ((0 : Matrix (Fin 1) (Fin 1) ℝ) - grad 0) +
          Real.sqrt 3)) / 32 ≤ 3 / 16 := by
      have hg0 : frobNorm ((0 : Matrix (Fin 1) (Fin 1) ℝ) - grad 0) = 0 := by
        unfold frobNorm; dsimp only [grad]; rw [sub_self, frobInner_zero_right_o61, Real.sqrt_zero]
      rw [hg0]; simp only [Nat.cast_one, min_self, Real.sqrt_one]; linarith
    exact h1.trans hconst
  have hC_zero : (21 : ℝ) / 64 ≤
      (T1 : ℝ)⁻¹ * ∑ t ∈ Finset.range T1, expProd asymNoiseProb (fun ω => frobNorm (grad (runC_0 ω t).W)) := by
    have hck_eq : (nsScalar (3 / 2) (-1 / 2) 0)^[k] 1 = 1 := by
      have hc := nsCubic_ratio_and_band (s := 1) (by norm_num) (by norm_num) k
      change 1 ≤ (nsScalar (3 / 2) (-1 / 2) 0)^[k] 1 ∧ (nsScalar (3 / 2) (-1 / 2) 0)^[k] 1 ≤ 1 at hc
      linarith
    have htail : ∀ t ∈ Finset.Ico 262144 T1,
        (7 / 16 : ℝ) ≤ expProd asymNoiseProb (fun ω => frobNorm (grad (runC_0 ω t).W)) :=
      fun t ht => (zeroMom_ns_persistent_bias (T := T1) (t := t) (k := k)
        (a := 3 / 2) (b := -1 / 2) (c := 0) (η := (32768 : ℝ)⁻¹)
        (by rw [hck_eq]; norm_num) (by norm_num) (by rw [hck_eq]; norm_num)
        (by rw [hck_eq]; have ht_ge : (262144 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp ht).1
            exact le_trans (by norm_num) ht_ge)
        (Finset.mem_Ico.mp ht).2.le).1
    have hsub : Finset.Ico 262144 T1 ⊆ Finset.range T1 := fun t ht =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
    have hsum := (Finset.sum_le_sum htail).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ =>
        expProd_nonneg hp.1 fun ω => frobNorm_nonneg _)
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    have hcard : ((T1 - 262144 : ℕ) : ℝ) = 786432 := by dsimp only [T1]; norm_num
    rw [hcard] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by dsimp only [T1]; norm_num : (0 : ℝ) ≤ (T1 : ℝ)⁻¹)
    have hlhs : (T1 : ℝ)⁻¹ * (786432 * (7 / 16 : ℝ)) = 21 / 64 := by dsimp only [T1]; norm_num
    linarith
  -- Part 2: Keller Jordan `NS_5` at `T2 = 2^24`, `s = 64`
  have hs2 : Real.sqrt (Real.sqrt (T2 : ℝ)) = 64 := by
    have h1 : Real.sqrt (T2 : ℝ) = 4096 := by
      dsimp only [T2]
      exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [h1]
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hJ_mom :
      (T2 : ℝ)⁻¹ * ∑ t ∈ Finset.range T2, expProd asymNoiseProb (fun ω => frobNorm (grad (runJ_m ω t).W)) ≤
        5 / 32 := by
    have h := stochMomNS_jordan_tuned_rate (m := 1) (n := 1) (k := 5) (T := T2) (by dsimp only [T2]; norm_num)
      hp.1 hp.2.1 (L_s := 1) (L_F := 1) (σ := Real.sqrt 3) (Δ := 0) (fStar := 0)
      (by norm_num) (by norm_num) (Real.sqrt_nonneg _) f grad asymNoiseMat 0 0 hΔ hf_lo
      (fun W X hX => by
        have := frobSmooth_implies_specSmooth (η := (Real.sqrt (Real.sqrt (T2 : ℝ)) ^ 3)⁻¹)
          f grad (by norm_num) hfs W X hX
        simpa only [min_self, Nat.cast_one, mul_one] using this)
      hlip (fun t _ W => hp.2.2.1 t W) (fun t _ W => hp.2.2.2 t W)
    have h1 := h.1
    rw [hs2] at h1
    have hrpow : (T2 : ℝ) ^ ((1 : ℝ) / 4) = 64 := by
      have : (T2 : ℝ) = (64 : ℝ) ^ (4 : ℕ) := by dsimp only [T2]; norm_num
      rw [this, ← Real.rpow_natCast (64 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64)]
      norm_num
    rw [hrpow] at h1
    have hb2 : (1 - ((64 : ℝ) ^ 2)⁻¹) = 1 - (4096 : ℝ)⁻¹ := by norm_num
    have he2 : ((64 : ℝ) ^ 3)⁻¹ = (262144 : ℝ)⁻¹ := by norm_num
    rw [hb2, he2] at h1
    have hconst : (0 / (17 / 25) + 1 * (121 / 100) ^ 2 / (2 * (17 / 25)) +
        (1 + (121 / 100) * Real.sqrt (min ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ)) / (17 / 25)) *
          (1 * (121 / 100) * Real.sqrt (min ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ)) +
            frobNorm ((0 : Matrix (Fin 1) (Fin 1) ℝ) - grad 0) + Real.sqrt 3)) / 64 ≤ 5 / 32 := by
      have hg0 : frobNorm ((0 : Matrix (Fin 1) (Fin 1) ℝ) - grad 0) = 0 := by
        unfold frobNorm; dsimp only [grad]; rw [sub_self, frobInner_zero_right_o61, Real.sqrt_zero]
      rw [hg0]; simp only [Nat.cast_one, min_self, Real.sqrt_one]; linarith
    exact h1.trans hconst
  have hJ_zero : (21 : ℝ) / 64 ≤
      (T2 : ℝ)⁻¹ * ∑ t ∈ Finset.range T2, expProd asymNoiseProb (fun ω => frobNorm (grad (runJ_0 ω t).W)) := by
    have hjb := nsJordan_ratio_and_band (s := 1) (by norm_num) (by norm_num) 5
    change (17 / 25 : ℝ) * 1 ≤ (nsScalar (6889 / 2000) (-191 / 40) (4063 / 2000))^[5] 1 ∧
      (nsScalar (6889 / 2000) (-191 / 40) (4063 / 2000))^[5] 1 ≤ 121 / 100 at hjb
    set c5 := (nsScalar (6889 / 2000) (-191 / 40) (4063 / 2000))^[5] 1
    have hc5_lo : (17 : ℝ) / 25 ≤ c5 := by linarith [hjb.1]
    have hc5_hi : c5 ≤ 121 / 100 := hjb.2
    have hc5_pos : 0 < c5 := by linarith
    have htail : ∀ t ∈ Finset.Ico 4194304 T2,
        (7 / 16 : ℝ) ≤ expProd asymNoiseProb (fun ω => frobNorm (grad (runJ_0 ω t).W)) :=
      fun t ht => (zeroMom_ns_persistent_bias (T := T2) (t := t) (k := 5)
        (a := 6889 / 2000) (b := -191 / 40) (c := 4063 / 2000) (η := (262144 : ℝ)⁻¹)
        hc5_pos (by norm_num) (by change c5 * (262144 : ℝ)⁻¹ ≤ 1 / 16; linarith [hc5_hi])
        (by
          rw [div_le_iff₀ (mul_pos hc5_pos (by norm_num))]
          have ht_ge : (4194304 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp ht).1
          nlinarith)
        (Finset.mem_Ico.mp ht).2.le).1
    have hsub : Finset.Ico 4194304 T2 ⊆ Finset.range T2 := fun t ht =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
    have hsum := (Finset.sum_le_sum htail).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ =>
        expProd_nonneg hp.1 fun ω => frobNorm_nonneg _)
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    have hcard : ((T2 - 4194304 : ℕ) : ℝ) = 12582912 := by dsimp only [T2]; norm_num
    rw [hcard] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by dsimp only [T2]; norm_num : (0 : ℝ) ≤ (T2 : ℝ)⁻¹)
    have hlhs : (T2 : ℝ)⁻¹ * (12582912 * (7 / 16 : ℝ)) = 21 / 64 := by dsimp only [T2]; norm_num
    linarith
  exact ⟨hC_mom, hC_zero, hJ_mom, hJ_zero⟩

/-- **O61 Witness 2 (`o61_det_2x2_jordan_witness`)**: Non-commuting `2×2` SPD quadratic
`f(W) = (1/2) ‖W A^{1/2}‖_F²` (`A = diag(4, 1)`, `W₀ = [[1, 1], [0, 1]]`, `[W₀, A] ≠ 0`, `M₀ = 0`,
`β = 1/2`, Keller Jordan `NS_5`) concrete `O(1/√T)` non-convex guarantee for ALL `T ≥ 1`. -/
theorem o61_det_2x2_jordan_witness {T : ℕ} (hT : 0 < T) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![4, 0], ![0, 1]]
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
    let f : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun W => (1 / 2 : ℝ) * frobInner W (W * A)
    let grad : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun W => W * A
    let run := detMomNSRun grad (6889 / 2000) (-191 / 40) (4063 / 2000) 5 (1 / 2)
      (Real.sqrt (T : ℝ))⁻¹ W₀ 0
    (W₀ * A ≠ A * W₀) ∧
    (∃ t < T, frobNorm (grad (run t).W) ≤ 100 / Real.sqrt (T : ℝ)) := by
  intro A W₀ f grad run
  have hnc : W₀ * A ≠ A * W₀ := fun h => by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [W₀, A, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hfs : ∀ W δ : Matrix (Fin 2) (Fin 2) ℝ,
      f (W + δ) ≤ f W + frobInner (grad W) δ + ((4 : ℝ) / 2) * frobNormSq δ := fun W δ => by
    have hsym : frobInner δ (W * A) = frobInner (W * A) δ := frobInner_comm_o61 _ _
    have hWδ : frobInner W (δ * A) = frobInner (W * A) δ := by
      simp [frobInner_eq_sum, Fintype.sum_prod_type, A, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hexp : f (W + δ) = f W + frobInner (grad W) δ + (1 / 2) * frobInner δ (δ * A) := by
      dsimp only [f, grad]
      rw [Matrix.add_mul, frobInner_add_left, frobInner_add_right_o61, frobInner_add_right_o61,
        hWδ, hsym]
      ring
    have hq : frobInner δ (δ * A) ≤ 4 * frobNormSq δ := by
      unfold frobNormSq
      simp [frobInner_eq_sum, Fintype.sum_prod_type, A, Matrix.mul_apply, Fin.sum_univ_two]
      nlinarith [sq_nonneg (δ 0 0), sq_nonneg (δ 0 1), sq_nonneg (δ 1 0), sq_nonneg (δ 1 1)]
    linarith
  have hlip : ∀ W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ,
      frobNorm (grad W₁ - grad W₂) ≤ 4 * frobNorm (W₁ - W₂) := fun W₁ W₂ => by
    have hsq : frobNormSq (grad W₁ - grad W₂) ≤ 16 * frobNormSq (W₁ - W₂) := by
      dsimp only [grad]
      simp [frobNormSq_eq_sum, A, Matrix.mul_apply, Fin.sum_univ_two]
      nlinarith [sq_nonneg (W₁ 0 0 - W₂ 0 0), sq_nonneg (W₁ 0 1 - W₂ 0 1),
        sq_nonneg (W₁ 1 0 - W₂ 1 0), sq_nonneg (W₁ 1 1 - W₂ 1 1)]
    have hfn : frobNorm (grad W₁ - grad W₂) ^ 2 ≤ (4 * frobNorm (W₁ - W₂)) ^ 2 := by
      rw [frobNorm_sq, mul_pow, frobNorm_sq]; linarith
    nlinarith [frobNorm_nonneg (grad W₁ - grad W₂), frobNorm_nonneg (W₁ - W₂)]
  have hf_lo : ∀ W : Matrix (Fin 2) (Fin 2) ℝ, (0 : ℝ) ≤ f W := fun W => by
    dsimp only [f]
    simp [frobInner_eq_sum, Fintype.sum_prod_type, A, Matrix.mul_apply, Fin.sum_univ_two]
    nlinarith [sq_nonneg (W 0 0), sq_nonneg (W 0 1), sq_nonneg (W 1 0), sq_nonneg (W 1 1)]
  have hf0 : f W₀ - 0 ≤ 3 := by
    dsimp only [f, W₀, A]
    norm_num [frobInner_eq_sum, Fintype.sum_prod_type, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet := detMomNS_sqrtT_rate (m := 2) (n := 2) (k := 5) (T := T)
    (a := 6889 / 2000) (b := -191 / 40) (c := 4063 / 2000)
    (α := 17 / 25) (γ := 121 / 100) (β := 1 / 2) (L_s := 8) (L_F := 4) (Δ := 3) (fStar := 0)
    hT (by norm_num) (by norm_num) (fun _ h0 h1 => nsJordan_ratio_and_band h0 h1 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) f grad W₀ 0 hf0 hf_lo
    (fun W X hX => by
      have := frobSmooth_implies_specSmooth (η := (Real.sqrt (T : ℝ))⁻¹)
        f grad (by norm_num) hfs W X hX
      simpa only [min_self, Nat.cast_ofNat, show (4 : ℝ) * 2 = 8 by norm_num] using this)
    hlip
  have hsr_lt : Real.sqrt 2 < 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hg0 : frobNorm ((0 : Matrix (Fin 2) (Fin 2) ℝ) - grad W₀) ≤ 5 := by
    have hsq : frobNormSq ((0 : Matrix (Fin 2) (Fin 2) ℝ) - grad W₀) = 18 := by
      dsimp only [grad, W₀, A]
      norm_num [frobNormSq_eq_sum, Matrix.mul_apply, Fin.sum_univ_two]
    have h1 : frobNorm ((0 : Matrix (Fin 2) (Fin 2) ℝ) - grad W₀) ^ 2 ≤ 25 := by
      rw [frobNorm_sq]
      change frobNormSq ((0 : Matrix (Fin 2) (Fin 2) ℝ) - grad W₀) ≤ 25
      rw [hsq]; norm_num
    nlinarith [frobNorm_nonneg ((0 : Matrix (Fin 2) (Fin 2) ℝ) - grad W₀)]
  have hC_le :
      (3 : ℝ) / (17 / 25) + 8 * (121 / 100) ^ 2 / (2 * (17 / 25)) +
        (1 + (121 / 100) * Real.sqrt (min 2 2 : ℝ) / (17 / 25)) * ((1 / 2) / (1 - 1 / 2)) *
          (4 * (121 / 100) * Real.sqrt (min 2 2 : ℝ) +
            frobNorm ((0 : Matrix (Fin 2) (Fin 2) ℝ) - grad W₀)) ≤ 100 := by
    simp only [min_self]
    nlinarith [Real.sqrt_nonneg 2, hsr_lt, hg0]
  rcases hdet.2 with ⟨t, ht, hgt⟩
  exact ⟨hnc, t, ht, hgt.trans (div_le_div_of_nonneg_right hC_le (Real.sqrt_nonneg _))⟩

end TheoryLab.NNSubRiemannian.O61MomFiniteNS
