import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# M41 (`M-7` | Level-2 Deepening toward `SOLID`: Information Theory, Compression & Rate-Distortion):
# Blahut–Arimoto Global `O(1/T)` Convergence (Csiszár–Tusnády 1984),
# Finite Kraft–McMillan & Shannon Source-Coding Optimality,
# and Lloyd–Max Optimal Scalar Quantization & Bennett `Δ²/12` Law

Deepens the Level-2 Information Theory, Compression & Rate-Distortion frontier (`M-7`, extending
`M37` beyond Gaussian sources to arbitrary finite discrete alphabets and optimal quantization):

1. **`blahut_arimoto_alternating_min_and_convergence`**:
   - For arbitrary finite source/reproduction alphabets `Fin m, Fin n` (`0 < m, 0 < n`),
     source simplex `p ∈ Δ`, arbitrary distortion matrix `d : Fin m → Fin n → ℝ`, inverse
     temperature `β > 0`, and strictly positive initial simplex `q₀ ∈ Δ⁺`:
     - Exact `Q`-step Pythagorean KL optimality gap:
       `F(Q, q_t) - F(Q_t, q_t) = ∑_x p_x KL(Q(·|x) ‖ Q_t(·|x)) ≥ 0` (unique on `p_x > 0`).
     - Exact `q`-step Pythagorean KL optimality gap:
       `F(Q_t, q) - F(Q_t, q_{t+1}) = KL(q_{t+1} ‖ q) ≥ 0` (unique iff `q = q_{t+1}`).
     - Monotone alternating descent `F_{t+1} ≤ F_t - ∑_x p_x KL(Q_t(·|x) ‖ Q_{t+1}(·|x)) - KL(q_{t+2} ‖ q_{t+1}) ≤ F_t`.
     - Exact **Csiszár–Tusnády (1984) 1-step bound** against ANY feasible `(Q*, q*)` with
       marginal `q*_y = ∑_x p_x Q*_{xy}` (allowing boundary zeros in `p, Q*, q*`):
       `F_t - F(Q*, q*) ≤ KL(q* ‖ q_t) - KL(q* ‖ q_{t+1})`.
     - Global **`O(1/T)` convergence rate**: for all `T ≥ 1`,
       `F_{T-1} - F(Q*, q*) ≤ KL(q* ‖ q₀) / T`, and for uniform `q₀ y = 1/n`,
       `F_{T-1} - F(Q*, q*) ≤ log n / T`!
     - Fejér KL monotonicity `KL(q* ‖ q_{t+1}) ≤ KL(q* ‖ q_t)` whenever `(Q*, q*)` is optimal.

2. **`kraft_shannon_source_coding_optimality`**:
   - **Kraft inequality** for prefix-free binary codes `c : Fin n → List Bool` by first-bit
     induction: `∑ i, 2⁻¹ ^ (c i).length ≤ 1`.
   - **Kraft–McMillan inequality** for ALL uniquely decodable binary codes via the `k`-th
     power length-counting generating-function bound: `∑ i, 2⁻¹ ^ (c i).length ≤ 1`.
   - **Shannon source-coding lower bound** for ANY simplex `p` and ANY Kraft-feasible real
     lengths `ℓ : Fin n → ℝ` (`∑ 2^(-ℓ_i) ≤ 1`):
     `H₂(p) ≤ ∑ p_i ℓ_i`, with equality iff `∑ 2^(-ℓ_i) = 1 ∧ ∀ i, p_i = 2^(-ℓ_i)`.
   - **Shannon–Fano integer ceiling upper bound** for ANY positive simplex `p` with
     `ℓ_i = ⌈-log₂ p_i⌉₊`: Kraft-feasible `∑ 2⁻¹ ^ ℓ_i ≤ 1` and `∑ p_i ℓ_i < H₂(p) + 1`.

3. **`lloyd_max_optimal_quantization`**:
   - **Voronoi midpoint threshold `iff`** (`c₀ < c₁`):
     `(x - c₀)² ≤ (x - c₁)² ↔ x ≤ (c₀ + c₁)/2` (plus exact `=` and `<` equivalences).
   - **Exact centroid Pythagorean MSE split** in ANY real inner product space `E` (`W > 0`):
     `∑ w_i ‖x_i - c‖² = ∑ w_i ‖x_i - μ‖² + W ‖μ - c‖²` (unique global minimizer `c = μ`).
   - **Monotone alternating Lloyd descent**: exact squared-shift drop on the centroid update,
     `D_{t+1} ≤ D_t` and `0 ≤ D_t` for all `t`, with strict decrease whenever any positive-weight
     cluster shifts its centroid.
   - **Exact Bennett / Panter–Dite uniform quantization law**: for any bin `[u, u + Δ]` (`Δ > 0`)
     with midpoint `m = u + Δ/2`, `∫ (x - c)² = Δ³/12 + Δ(c - m)²`, average MSE `= Δ²/12`;
     for `[a, b]` (`a < b`) with `K ≥ 1` equal bins (`Δ = (b - a)/K`), total MSE `= (b - a) Δ²/12`
     and normalized average MSE `= Δ²/12 = (b - a)² / (12 K²)`.

4. **`blahut_kraft_lloyd_m41_witness`**:
   - Binary symmetric source (`m = n = 2`, `p = (1/2, 1/2)`, Hamming distortion, ANY `β > 0`):
     exact fixed point `q* = (1/2, 1/2)`, exact `F* = -log((1 + e^{-β})/2)`, global optimality
     among all feasible `(Q, q)` with `q = marg p Q`, strict 1-step decrease `F₁ < F₀` from
     `q₀ = (3/4, 1/4)`, and `F_{T-1} - F* ≤ log 2 / T` for all `T ≥ 1`.
   - Tight prefix-free code `[[false], [true, false], [true, true]]` on `p = (1/2, 1/4, 1/4)`:
     prefix-free, Kraft sum `= 1`, `H₂(p) = 3/2`, expected length `= 3/2`.
   - `K = 4` uniform quantization on `[0, 1]` (`Δ = 1/4`): normalized MSE `= 1/192`, single-bin
     integral on `[0, 1/4]` `= 1/768`, single-bin normalized MSE on `[0, 1/4]` `= 1/192`, and
     `K = 2` normalized MSE on `[0, 1/4]` `= 1/768`.
   - Concrete 2-cluster Lloyd step witness (`[0, 2, 10, 12]`, `c₀ = [0, 4] → c₁ = [1, 11]`,
     MSE `104 → 4` with exact shift drop `100`).
-/

namespace TheoryLab.NNSubRiemannian.M41

open BigOperators

/-- Probability simplex on `Fin n`. -/
def IsSimplex {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Strictly positive probability simplex on `Fin n`. -/
def IsPosSimplex {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∑ i, p i = 1

/-- KL integrand handling boundary zero `0 * log(0 / b) = 0`. -/
noncomputable def klTerm (a b : ℝ) : ℝ :=
  if a = 0 then 0 else a * Real.log (a / b)

/-- Discrete KL divergence (in nats), allowing boundary zeros in `p`. -/
noncomputable def klDiv {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, klTerm (p i) (q i)

private lemma klTerm_ge_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ klTerm a b := by
  unfold klTerm
  by_cases h0 : a = 0
  · simp [h0, hb.le]
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
    simp only [h0, ↓reduceIte]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb hap)
    have hflip : Real.log (a / b) = -Real.log (b / a) := by
      rw [← Real.log_inv, inv_div]
    have hmul : a * Real.log (b / a) ≤ a * (b / a - 1) :=
      mul_le_mul_of_nonneg_left hlog hap.le
    have hsimp : a * (b / a - 1) = b - a := by field_simp [hap.ne']
    rw [hflip]; linarith [hmul, hsimp]

private lemma klTerm_gt_sub_of_ne {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hne : a ≠ b) :
    a - b < klTerm a b := by
  unfold klTerm
  by_cases h0 : a = 0
  · simp [h0, hb]
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
    simp only [h0, ↓reduceIte]
    have hratio_ne : b / a ≠ 1 := by
      intro h1
      exact hne ((div_eq_one_iff_eq hap.ne').mp h1).symm
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hb hap) hratio_ne
    have hflip : Real.log (a / b) = -Real.log (b / a) := by
      rw [← Real.log_inv, inv_div]
    have hmul : a * Real.log (b / a) < a * (b / a - 1) :=
      mul_lt_mul_of_pos_left hlog hap
    have hsimp : a * (b / a - 1) = b - a := by field_simp [hap.ne']
    rw [hflip]; linarith [hmul, hsimp]

private lemma gibbs_kl_nonneg_and_eq_zero {n : ℕ} {p q : Fin n → ℝ}
    (hp : IsSimplex p) (hq : IsPosSimplex q) :
    0 ≤ klDiv p q ∧ (klDiv p q = 0 ↔ p = q) := by
  have hsum_diff : ∑ i : Fin n, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
  have hnn : 0 ≤ klDiv p q := by
    unfold klDiv
    calc (0 : ℝ) = ∑ i : Fin n, (p i - q i) := hsum_diff.symm
      _ ≤ ∑ i : Fin n, klTerm (p i) (q i) :=
          Finset.sum_le_sum fun i _ => klTerm_ge_sub (hp.1 i) (hq.1 i)
  refine ⟨hnn, ?_, ?_⟩
  · intro hz
    funext i
    by_contra hne
    have hlt : ∑ j : Fin n, (p j - q j) < ∑ j : Fin n, klTerm (p j) (q j) :=
      Finset.sum_lt_sum (fun j _ => klTerm_ge_sub (hp.1 j) (hq.1 j))
        ⟨i, Finset.mem_univ i, klTerm_gt_sub_of_ne (hp.1 i) (hq.1 i) hne⟩
    unfold klDiv at hz
    linarith
  · intro heq
    subst heq
    unfold klDiv klTerm
    refine Finset.sum_eq_zero fun i _ => ?_
    have hpos := hq.1 i
    simp [hpos.ne']

/-! ## Section 1: Blahut–Arimoto Alternating Minimization & Csiszár–Tusnády `O(1/T)` Rate -/

/-- Blahut–Arimoto partition function `Z(x) = ∑_y q(y) exp(-β d(x, y))`. -/
noncomputable def baZ {m n : ℕ} (d : Fin m → Fin n → ℝ) (β : ℝ)
    (q : Fin n → ℝ) (x : Fin m) : ℝ :=
  ∑ y : Fin n, q y * Real.exp (-β * d x y)

/-- Blahut–Arimoto conditional channel update `Q(y | x) = q(y) exp(-β d(x, y)) / Z(x)`. -/
noncomputable def baQStep {m n : ℕ} (d : Fin m → Fin n → ℝ) (β : ℝ)
    (q : Fin n → ℝ) (x : Fin m) (y : Fin n) : ℝ :=
  q y * Real.exp (-β * d x y) / baZ d β q x

/-- Marginalization `q'(y) = ∑_x p(x) Q(y | x)`. -/
noncomputable def baMarg {m n : ℕ} (p : Fin m → ℝ) (Q : Fin m → Fin n → ℝ) (y : Fin n) : ℝ :=
  ∑ x : Fin m, p x * Q x y

/-- Blahut–Arimoto `q`-step update `q_{t+1}(y) = ∑_x p(x) Q_t(y | x)`. -/
noncomputable def baqStep {m n : ℕ} (p : Fin m → ℝ) (d : Fin m → Fin n → ℝ) (β : ℝ)
    (q : Fin n → ℝ) (y : Fin n) : ℝ :=
  baMarg p (baQStep d β q) y

/-- Blahut–Arimoto iterate sequence `q_t` starting from `q₀`. -/
noncomputable def baSeq {m n : ℕ} (p : Fin m → ℝ) (d : Fin m → Fin n → ℝ) (β : ℝ)
    (q₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => q₀
  | t + 1 => baqStep p d β (baSeq p d β q₀ t)

/-- Rate-distortion free-energy Lagrangian `F(Q, q) = ∑_x p_x ∑_y [Q_{xy} log(Q_{xy}/q_y) + β Q_{xy} d_{xy}]`. -/
noncomputable def baFreeEnergy {m n : ℕ} (p : Fin m → ℝ) (d : Fin m → Fin n → ℝ) (β : ℝ)
    (Q : Fin m → Fin n → ℝ) (q : Fin n → ℝ) : ℝ :=
  ∑ x : Fin m, p x * (klDiv (Q x) q + β * ∑ y : Fin n, Q x y * d x y)

private lemma baZ_pos {m n : ℕ} (hn : 0 < n) (d : Fin m → Fin n → ℝ) (β : ℝ)
    {q : Fin n → ℝ} (hq : ∀ y, 0 < q y) (x : Fin m) :
    0 < baZ d β q x := by
  unfold baZ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun y _ => mul_pos (hq y) (Real.exp_pos _)) Finset.univ_nonempty

private lemma baQStep_pos_simplex {m n : ℕ} (hn : 0 < n) (d : Fin m → Fin n → ℝ) (β : ℝ)
    {q : Fin n → ℝ} (hq : ∀ y, 0 < q y) (x : Fin m) :
    IsPosSimplex (baQStep d β q x) := by
  have hZ := baZ_pos hn d β hq x
  refine ⟨fun y => div_pos (mul_pos (hq y) (Real.exp_pos _)) hZ, ?_⟩
  unfold baQStep
  rw [← Finset.sum_div]
  exact div_self hZ.ne'

private lemma baqStep_pos_simplex {m n : ℕ} (hn : 0 < n) {p : Fin m → ℝ} (hp : IsSimplex p)
    (d : Fin m → Fin n → ℝ) (β : ℝ) {q : Fin n → ℝ} (hq : ∀ y, 0 < q y) :
    IsPosSimplex (baqStep p d β q) := by
  have hQ := fun x => baQStep_pos_simplex hn d β hq x
  have hpos : ∀ y, 0 < baqStep p d β q y := by
    intro y
    unfold baqStep baMarg
    have hex : ∃ x₀ : Fin m, 0 < p x₀ := by
      by_contra h
      push_neg at h
      have hz : ∑ x : Fin m, p x = 0 :=
        Finset.sum_eq_zero fun x _ => le_antisymm (h x) (hp.1 x)
      linarith [hp.2]
    rcases hex with ⟨x₀, hx₀⟩
    exact Finset.sum_pos' (fun x _ => mul_nonneg (hp.1 x) ((hQ x).1 y).le)
      ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ ((hQ x₀).1 y)⟩
  have hsum : ∑ y : Fin n, baqStep p d β q y = 1 := by
    unfold baqStep baMarg
    rw [Finset.sum_comm]
    calc ∑ x : Fin m, ∑ y : Fin n, p x * baQStep d β q x y
        = ∑ x : Fin m, p x * ∑ y : Fin n, baQStep d β q x y :=
          Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ x : Fin m, p x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [(hQ x).2, mul_one]
      _ = 1 := hp.2
  exact ⟨hpos, hsum⟩

private lemma baSeq_pos_simplex {m n : ℕ} (hn : 0 < n) {p : Fin m → ℝ} (hp : IsSimplex p)
    (d : Fin m → Fin n → ℝ) (β : ℝ) {q₀ : Fin n → ℝ} (hq₀ : IsPosSimplex q₀) (t : ℕ) :
    IsPosSimplex (baSeq p d β q₀ t) := by
  induction t with
  | zero => exact hq₀
  | succ t ih => exact baqStep_pos_simplex hn hp d β ih.1

private lemma ba_Q_step_freeEnergy_eq {m n : ℕ} (hn : 0 < n)
    (p : Fin m → ℝ) (d : Fin m → Fin n → ℝ) (β : ℝ)
    {q : Fin n → ℝ} (hq : ∀ y, 0 < q y) :
    baFreeEnergy p d β (baQStep d β q) q = -∑ x : Fin m, p x * Real.log (baZ d β q x) := by
  unfold baFreeEnergy
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hZ := baZ_pos hn d β hq x
  have hQ := baQStep_pos_simplex hn d β hq x
  have hterm : ∀ y : Fin n,
      klTerm (baQStep d β q x y) (q y) + β * (baQStep d β q x y * d x y) =
        -(baQStep d β q x y * Real.log (baZ d β q x)) := by
    intro y
    have hQy := hQ.1 y
    have hqy := hq y
    unfold klTerm
    simp only [hQy.ne', ↓reduceIte]
    have hdiv : baQStep d β q x y / q y = Real.exp (-β * d x y) / baZ d β q x := by
      unfold baQStep
      field_simp [hqy.ne', hZ.ne']
    rw [hdiv, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    ring
  have hsum : klDiv (baQStep d β q x) q + β * ∑ y : Fin n, baQStep d β q x y * d x y =
      -Real.log (baZ d β q x) := by
    unfold klDiv
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    calc ∑ y : Fin n, (klTerm (baQStep d β q x y) (q y) + β * (baQStep d β q x y * d x y))
        = ∑ y : Fin n, -(baQStep d β q x y * Real.log (baZ d β q x)) :=
          Finset.sum_congr rfl fun y _ => hterm y
      _ = -(∑ y : Fin n, baQStep d β q x y * Real.log (baZ d β q x)) := Finset.sum_neg_distrib _
      _ = -((∑ y : Fin n, baQStep d β q x y) * Real.log (baZ d β q x)) := by
          rw [Finset.sum_mul]
      _ = -Real.log (baZ d β q x) := by rw [hQ.2, one_mul]
  rw [hsum]
  ring

private lemma ba_Q_step_pythagorean {m n : ℕ} (hn : 0 < n)
    {p : Fin m → ℝ} (_hp : IsSimplex p) (d : Fin m → Fin n → ℝ) (β : ℝ)
    {q : Fin n → ℝ} (hq : ∀ y, 0 < q y)
    {Q : Fin m → Fin n → ℝ} (hQ : ∀ x, IsSimplex (Q x)) :
    baFreeEnergy p d β Q q - baFreeEnergy p d β (baQStep d β q) q =
      ∑ x : Fin m, p x * klDiv (Q x) (baQStep d β q x) := by
  rw [ba_Q_step_freeEnergy_eq hn p d β hq]
  unfold baFreeEnergy
  rw [sub_neg_eq_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hZ := baZ_pos hn d β hq x
  have hQopt := baQStep_pos_simplex hn d β hq x
  have hinner : klDiv (Q x) q + β * ∑ y : Fin n, Q x y * d x y + Real.log (baZ d β q x) =
      klDiv (Q x) (baQStep d β q x) := by
    have hlogsum : Real.log (baZ d β q x) = ∑ y : Fin n, Q x y * Real.log (baZ d β q x) := by
      rw [← Finset.sum_mul, (hQ x).2, one_mul]
    unfold klDiv
    rw [Finset.mul_sum, hlogsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold klTerm
    by_cases h0 : Q x y = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hqy := hq y
      have hQy := hQopt.1 y
      have hlog : Real.log (Q x y / baQStep d β q x y) =
          Real.log (Q x y / q y) + β * d x y + Real.log (baZ d β q x) := by
        have hratio : Q x y / baQStep d β q x y =
            (Q x y / q y) * baZ d β q x * Real.exp (β * d x y) := by
          unfold baQStep
          rw [neg_mul, Real.exp_neg]
          field_simp [hqy.ne', hZ.ne', (Real.exp_pos (β * d x y)).ne']
        have hQpos_xy : 0 < Q x y := lt_of_le_of_ne ((hQ x).1 y) (Ne.symm h0)
        rw [hratio, Real.log_mul (mul_pos (div_pos hQpos_xy hqy) hZ).ne' (Real.exp_pos _).ne',
            Real.log_mul (div_pos hQpos_xy hqy).ne' hZ.ne',
            Real.log_exp]
        ring
      rw [hlog]
      ring
  linarith [congrArg (p x * ·) hinner]

private lemma ba_q_step_pythagorean {m n : ℕ}
    {p : Fin m → ℝ} (d : Fin m → Fin n → ℝ) (β : ℝ)
    {Q : Fin m → Fin n → ℝ} (hQpos : ∀ x y, 0 < Q x y)
    {q : Fin n → ℝ} (hq : ∀ y, 0 < q y)
    (hq'pos : ∀ y, 0 < baMarg p Q y) :
    baFreeEnergy p d β Q q - baFreeEnergy p d β Q (baMarg p Q) =
      klDiv (baMarg p Q) q := by
  unfold baFreeEnergy
  rw [← Finset.sum_sub_distrib]
  have h1 : ∀ x : Fin m,
      p x * (klDiv (Q x) q + β * ∑ y : Fin n, Q x y * d x y) -
      p x * (klDiv (Q x) (baMarg p Q) + β * ∑ y : Fin n, Q x y * d x y) =
      ∑ y : Fin n, (p x * Q x y) * Real.log (baMarg p Q y / q y) := by
    intro x
    have hdiff : klDiv (Q x) q - klDiv (Q x) (baMarg p Q) =
        ∑ y : Fin n, Q x y * Real.log (baMarg p Q y / q y) := by
      unfold klDiv klTerm
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hQxy := hQpos x y
      simp only [hQxy.ne', ↓reduceIte]
      rw [Real.log_div hQxy.ne' (hq y).ne', Real.log_div hQxy.ne' (hq'pos y).ne',
          Real.log_div (hq'pos y).ne' (hq y).ne']
      ring
    calc p x * (klDiv (Q x) q + β * ∑ y : Fin n, Q x y * d x y) -
          p x * (klDiv (Q x) (baMarg p Q) + β * ∑ y : Fin n, Q x y * d x y)
        = p x * (klDiv (Q x) q - klDiv (Q x) (baMarg p Q)) := by ring
      _ = p x * ∑ y : Fin n, Q x y * Real.log (baMarg p Q y / q y) := by rw [hdiff]
      _ = ∑ y : Fin n, (p x * Q x y) * Real.log (baMarg p Q y / q y) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
  calc ∑ x : Fin m,
        (p x * (klDiv (Q x) q + β * ∑ y : Fin n, Q x y * d x y) -
         p x * (klDiv (Q x) (baMarg p Q) + β * ∑ y : Fin n, Q x y * d x y))
      = ∑ x : Fin m, ∑ y : Fin n, (p x * Q x y) * Real.log (baMarg p Q y / q y) :=
        Finset.sum_congr rfl fun x _ => h1 x
    _ = ∑ y : Fin n, ∑ x : Fin m, (p x * Q x y) * Real.log (baMarg p Q y / q y) :=
        Finset.sum_comm
    _ = ∑ y : Fin n, baMarg p Q y * Real.log (baMarg p Q y / q y) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul]
        rfl
    _ = klDiv (baMarg p Q) q := by
        unfold klDiv klTerm
        refine Finset.sum_congr rfl fun y _ => ?_
        simp [(hq'pos y).ne']

private lemma ba_marg_freeEnergy_diff {m n : ℕ}
    {p : Fin m → ℝ} (hp : IsSimplex p) (d : Fin m → Fin n → ℝ) (β : ℝ)
    {Q : Fin m → Fin n → ℝ} (hQ : ∀ x, IsSimplex (Q x))
    {q : Fin n → ℝ} (hq : ∀ y, 0 < q y) :
    baFreeEnergy p d β Q q - baFreeEnergy p d β Q (baMarg p Q) =
      klDiv (baMarg p Q) q := by
  unfold baFreeEnergy
  rw [← Finset.sum_sub_distrib]
  have hmarg_zero : ∀ x y, p x * Q x y ≠ 0 → baMarg p Q y ≠ 0 := by
    intro x y hne hz
    have hpos : 0 < p x * Q x y := lt_of_le_of_ne (mul_nonneg (hp.1 x) ((hQ x).1 y)) (Ne.symm hne)
    have hsum_pos : 0 < baMarg p Q y :=
      Finset.sum_pos' (fun x' _ => mul_nonneg (hp.1 x') ((hQ x').1 y))
        ⟨x, Finset.mem_univ x, hpos⟩
    exact hsum_pos.ne' hz
  have h1 : ∀ x : Fin m,
      p x * (klDiv (Q x) q + β * ∑ y : Fin n, Q x y * d x y) -
      p x * (klDiv (Q x) (baMarg p Q) + β * ∑ y : Fin n, Q x y * d x y) =
      ∑ y : Fin n, if p x * Q x y = 0 then 0
        else (p x * Q x y) * Real.log (baMarg p Q y / q y) := by
    intro x
    have hdiff : p x * (klDiv (Q x) q - klDiv (Q x) (baMarg p Q)) =
        ∑ y : Fin n, if p x * Q x y = 0 then 0
          else (p x * Q x y) * Real.log (baMarg p Q y / q y) := by
      unfold klDiv klTerm
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hpx : p x = 0
      · simp [hpx]
      · by_cases hQxy : Q x y = 0
        · simp [hQxy]
        · have hne : p x * Q x y ≠ 0 := mul_ne_zero hpx hQxy
          have hmne : baMarg p Q y ≠ 0 := hmarg_zero x y hne
          have hQp : 0 < Q x y := lt_of_le_of_ne ((hQ x).1 y) (Ne.symm hQxy)
          have hmp : 0 < baMarg p Q y :=
            lt_of_le_of_ne (Finset.sum_nonneg fun x' _ => mul_nonneg (hp.1 x') ((hQ x').1 y))
              (Ne.symm hmne)
          simp only [hQxy, hne, ↓reduceIte]
          rw [Real.log_div hQp.ne' (hq y).ne', Real.log_div hQp.ne' hmp.ne',
              Real.log_div hmp.ne' (hq y).ne']
          ring
    linarith [hdiff]
  calc ∑ x : Fin m,
        (p x * (klDiv (Q x) q + β * ∑ y : Fin n, Q x y * d x y) -
         p x * (klDiv (Q x) (baMarg p Q) + β * ∑ y : Fin n, Q x y * d x y))
      = ∑ x : Fin m, ∑ y : Fin n,
          if p x * Q x y = 0 then 0 else (p x * Q x y) * Real.log (baMarg p Q y / q y) :=
        Finset.sum_congr rfl fun x _ => h1 x
    _ = ∑ y : Fin n, ∑ x : Fin m,
          if p x * Q x y = 0 then 0 else (p x * Q x y) * Real.log (baMarg p Q y / q y) :=
        Finset.sum_comm
    _ = klDiv (baMarg p Q) q := by
        unfold klDiv klTerm
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hmy : baMarg p Q y = 0
        · simp only [hmy, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hne : p x * Q x y = 0
          · simp [hne]
          · exact absurd hmy (hmarg_zero x y hne)
        · simp only [hmy, ↓reduceIte]
          have hrew : ∑ x : Fin m,
              (if p x * Q x y = 0 then (0 : ℝ) else (p x * Q x y) * Real.log (baMarg p Q y / q y)) =
              ∑ x : Fin m, (p x * Q x y) * Real.log (baMarg p Q y / q y) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hne : p x * Q x y = 0 <;> simp [hne]
          rw [hrew, ← Finset.sum_mul]
          rfl

private lemma kl_convexity_dpi {m n : ℕ}
    {p : Fin m → ℝ} (hp : IsSimplex p)
    {QStar Q : Fin m → Fin n → ℝ}
    (hQStar : ∀ x, IsSimplex (QStar x))
    (hQpos : ∀ x y, 0 < Q x y)
    (hmp_pos : ∀ y, 0 < baMarg p Q y) :
    klDiv (baMarg p QStar) (baMarg p Q) ≤ ∑ x : Fin m, p x * klDiv (QStar x) (Q x) := by
  have hpoint : ∀ x y,
      (p x * QStar x y) - (baMarg p QStar y / baMarg p Q y) * (p x * Q x y) ≤
      p x * klTerm (QStar x y) (Q x y) -
        (if p x * QStar x y = 0 then 0
          else (p x * QStar x y) * Real.log (baMarg p QStar y / baMarg p Q y)) := by
    intro x y
    have hpx : 0 ≤ p x := hp.1 x
    have hqs : 0 ≤ QStar x y := (hQStar x).1 y
    have hqpos : 0 < Q x y := hQpos x y
    have hmQ : 0 < baMarg p Q y := hmp_pos y
    have hmS : 0 ≤ baMarg p QStar y :=
      Finset.sum_nonneg fun x' _ => mul_nonneg (hp.1 x') ((hQStar x').1 y)
    by_cases hne : p x * QStar x y = 0
    · simp only [hne, ↓reduceIte, sub_zero, zero_sub]
      have hterm0 : p x * klTerm (QStar x y) (Q x y) = 0 := by
        unfold klTerm
        rcases mul_eq_zero.mp hne with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [hterm0]
      have hnn : 0 ≤ (baMarg p QStar y / baMarg p Q y) * (p x * Q x y) :=
        mul_nonneg (div_nonneg hmS hmQ.le) (mul_nonneg hpx hqpos.le)
      linarith
    · have hprod_pos : 0 < p x * QStar x y :=
        lt_of_le_of_ne (mul_nonneg hpx hqs) (Ne.symm hne)
      have hpx_pos : 0 < p x := (pos_of_mul_pos_left hprod_pos hqs)
      have hqs_pos : 0 < QStar x y := (pos_of_mul_pos_right hprod_pos hpx)
      have hmS_pos : 0 < baMarg p QStar y :=
        Finset.sum_pos' (fun x' _ => mul_nonneg (hp.1 x') ((hQStar x').1 y))
          ⟨x, Finset.mem_univ x, hprod_pos⟩
      have hu_pos : 0 < (Q x y * baMarg p QStar y) / (QStar x y * baMarg p Q y) :=
        div_pos (mul_pos hqpos hmS_pos) (mul_pos hqs_pos hmQ)
      have hlog := Real.log_le_sub_one_of_pos hu_pos
      have hlog_eq : -Real.log ((Q x y * baMarg p QStar y) / (QStar x y * baMarg p Q y)) =
          Real.log (QStar x y / Q x y) - Real.log (baMarg p QStar y / baMarg p Q y) := by
        rw [Real.log_div (mul_pos hqpos hmS_pos).ne' (mul_pos hqs_pos hmQ).ne',
            Real.log_mul hqpos.ne' hmS_pos.ne',
            Real.log_mul hqs_pos.ne' hmQ.ne',
            Real.log_div hqs_pos.ne' hqpos.ne',
            Real.log_div hmS_pos.ne' hmQ.ne']
        ring
      have hmul := mul_le_mul_of_nonneg_left (show 1 - (Q x y * baMarg p QStar y) /
          (QStar x y * baMarg p Q y) ≤
          Real.log (QStar x y / Q x y) - Real.log (baMarg p QStar y / baMarg p Q y) by linarith)
        hprod_pos.le
      unfold klTerm
      simp only [hqs_pos.ne', hne, ↓reduceIte]
      have hlhs : (p x * QStar x y) *
          (1 - (Q x y * baMarg p QStar y) / (QStar x y * baMarg p Q y)) =
          p x * QStar x y - baMarg p QStar y / baMarg p Q y * (p x * Q x y) := by
        field_simp [hqs_pos.ne', hmQ.ne']
      linarith [hmul, hlhs]
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpoint x y
  have hLHS : ∑ x : Fin m, ∑ y : Fin n,
      ((p x * QStar x y) - (baMarg p QStar y / baMarg p Q y) * (p x * Q x y)) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun x y => p x * QStar x y),
        Finset.sum_comm (f := fun x y => (baMarg p QStar y / baMarg p Q y) * (p x * Q x y))]
    have hA : ∑ y : Fin n, ∑ x : Fin m, p x * QStar x y = ∑ y : Fin n, baMarg p QStar y := rfl
    have hB : ∑ y : Fin n, ∑ x : Fin m, (baMarg p QStar y / baMarg p Q y) * (p x * Q x y) =
        ∑ y : Fin n, baMarg p QStar y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum]
      exact div_mul_cancel₀ _ (hmp_pos y).ne'
    linarith
  have hRHS1 : ∑ x : Fin m, ∑ y : Fin n, p x * klTerm (QStar x y) (Q x y) =
      ∑ x : Fin m, p x * klDiv (QStar x) (Q x) :=
    Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  have hRHS2 : ∑ x : Fin m, ∑ y : Fin n,
      (if p x * QStar x y = 0 then (0 : ℝ)
        else (p x * QStar x y) * Real.log (baMarg p QStar y / baMarg p Q y)) =
      klDiv (baMarg p QStar) (baMarg p Q) := by
    rw [Finset.sum_comm]
    unfold klDiv klTerm
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hmy : baMarg p QStar y = 0
    · simp only [hmy, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hne : p x * QStar x y = 0
      · simp [hne]
      · exfalso
        have hpos : 0 < baMarg p QStar y :=
          Finset.sum_pos' (fun x' _ => mul_nonneg (hp.1 x') ((hQStar x').1 y))
            ⟨x, Finset.mem_univ x,
              lt_of_le_of_ne (mul_nonneg (hp.1 x) ((hQStar x).1 y)) (Ne.symm hne)⟩
        exact hpos.ne' hmy
    · simp only [hmy, ↓reduceIte]
      have hrew : ∑ x : Fin m,
          (if p x * QStar x y = 0 then (0 : ℝ)
            else (p x * QStar x y) * Real.log (baMarg p QStar y / baMarg p Q y)) =
          ∑ x : Fin m, (p x * QStar x y) * Real.log (baMarg p QStar y / baMarg p Q y) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hne : p x * QStar x y = 0 <;> simp [hne]
      rw [hrew, ← Finset.sum_mul]
      rfl
  have hsum' :
      (∑ x : Fin m, ∑ y : Fin n, p x * QStar x y) -
        (∑ x : Fin m, ∑ y : Fin n, (baMarg p QStar y / baMarg p Q y) * (p x * Q x y)) ≤
      (∑ x : Fin m, ∑ y : Fin n, p x * klTerm (QStar x y) (Q x y)) -
        (∑ x : Fin m, ∑ y : Fin n,
          if p x * QStar x y = 0 then (0 : ℝ)
          else (p x * QStar x y) * Real.log (baMarg p QStar y / baMarg p Q y)) := by
    have hL : ∑ x : Fin m, ∑ y : Fin n,
        ((p x * QStar x y) - (baMarg p QStar y / baMarg p Q y) * (p x * Q x y)) =
        (∑ x : Fin m, ∑ y : Fin n, p x * QStar x y) -
          (∑ x : Fin m, ∑ y : Fin n, (baMarg p QStar y / baMarg p Q y) * (p x * Q x y)) := by
      simp_rw [Finset.sum_sub_distrib]
    have hR : ∑ x : Fin m, ∑ y : Fin n,
        (p x * klTerm (QStar x y) (Q x y) -
          (if p x * QStar x y = 0 then (0 : ℝ)
            else (p x * QStar x y) * Real.log (baMarg p QStar y / baMarg p Q y))) =
        (∑ x : Fin m, ∑ y : Fin n, p x * klTerm (QStar x y) (Q x y)) -
          (∑ x : Fin m, ∑ y : Fin n,
            if p x * QStar x y = 0 then (0 : ℝ)
            else (p x * QStar x y) * Real.log (baMarg p QStar y / baMarg p Q y)) := by
      simp_rw [Finset.sum_sub_distrib]
    linarith [hsum, hL, hR]
  have hLHS' : (∑ x : Fin m, ∑ y : Fin n, p x * QStar x y) -
      (∑ x : Fin m, ∑ y : Fin n, (baMarg p QStar y / baMarg p Q y) * (p x * Q x y)) = 0 := by
    have hL : ∑ x : Fin m, ∑ y : Fin n,
        ((p x * QStar x y) - (baMarg p QStar y / baMarg p Q y) * (p x * Q x y)) =
        (∑ x : Fin m, ∑ y : Fin n, p x * QStar x y) -
          (∑ x : Fin m, ∑ y : Fin n, (baMarg p QStar y / baMarg p Q y) * (p x * Q x y)) := by
      simp_rw [Finset.sum_sub_distrib]
    linarith [hLHS, hL]
  linarith [hsum', hLHS', hRHS1, hRHS2]

/-- **Theorem 1 (Blahut–Arimoto Alternating Minimization & Csiszár–Tusnády `O(1/T)` Rate)**:
    Exact `Q`-step and `q`-step Pythagorean KL optimality gaps, strict monotonicity,
    Csiszár–Tusnády 1-step telescoping inequality, global `O(1/T)` convergence (with explicit
    `log n / T` bound under uniform initialization), and Fejér KL monotonicity at optimality. -/
theorem blahut_arimoto_alternating_min_and_convergence {m n : ℕ}
    (hn : 0 < n) {p : Fin m → ℝ} (hp : IsSimplex p)
    (d : Fin m → Fin n → ℝ) (β : ℝ)
    {q₀ : Fin n → ℝ} (hq₀ : IsPosSimplex q₀) :
    let qSeq := baSeq p d β q₀
    let QSeq := fun t => baQStep d β (qSeq t)
    let FSeq := fun t => baFreeEnergy p d β (QSeq t) (qSeq (t + 1))
    -- (a) Strict positivity and simplex invariance
    (∀ t, IsPosSimplex (qSeq t) ∧ ∀ x, IsPosSimplex (QSeq t x)) ∧
    -- (b) Exact Q-step Pythagorean KL gap & optimality
    (∀ t Q, (∀ x, IsSimplex (Q x)) →
      baFreeEnergy p d β Q (qSeq t) - baFreeEnergy p d β (QSeq t) (qSeq t) =
        ∑ x : Fin m, p x * klDiv (Q x) (QSeq t x) ∧
      0 ≤ ∑ x : Fin m, p x * klDiv (Q x) (QSeq t x)) ∧
    -- (c) Exact q-step Pythagorean KL gap & uniqueness
    (∀ t q, IsPosSimplex q →
      baFreeEnergy p d β (QSeq t) q - FSeq t = klDiv (qSeq (t + 1)) q ∧
      0 ≤ klDiv (qSeq (t + 1)) q ∧
      (klDiv (qSeq (t + 1)) q = 0 ↔ q = qSeq (t + 1))) ∧
    -- (d) Monotone descent with exact double-KL decrement
    (∀ t,
      FSeq t - FSeq (t + 1) =
        ∑ x : Fin m, p x * klDiv (QSeq t x) (QSeq (t + 1) x) +
        klDiv (qSeq (t + 2)) (qSeq (t + 1)) ∧
      FSeq (t + 1) ≤ FSeq t) ∧
    -- (e) Csiszár–Tusnády 1-step bound against any feasible (Q*, q*) with q* = marg p Q*
    (∀ QStar qStar, (∀ x, IsSimplex (QStar x)) → qStar = baMarg p QStar →
      ∀ t, FSeq t - baFreeEnergy p d β QStar qStar ≤
        klDiv qStar (qSeq t) - klDiv qStar (qSeq (t + 1))) ∧
    -- (f) Global O(1/T) rate (and log n / T for uniform q₀)
    (∀ QStar qStar, (∀ x, IsSimplex (QStar x)) → qStar = baMarg p QStar →
      ∀ T : ℕ, 1 ≤ T →
        FSeq (T - 1) - baFreeEnergy p d β QStar qStar ≤ klDiv qStar q₀ / (T : ℝ) ∧
        ((∀ y, q₀ y = (n : ℝ)⁻¹) →
          FSeq (T - 1) - baFreeEnergy p d β QStar qStar ≤ Real.log (n : ℝ) / (T : ℝ))) ∧
    -- (g) Fejér KL monotonicity when (Q*, q*) is a global minimizer
    (∀ QStar qStar, (∀ x, IsSimplex (QStar x)) → qStar = baMarg p QStar →
      (∀ t, baFreeEnergy p d β QStar qStar ≤ FSeq t) →
      ∀ t, klDiv qStar (qSeq (t + 1)) ≤ klDiv qStar (qSeq t)) := by
  intro qSeq QSeq FSeq
  have hpos : ∀ t, IsPosSimplex (qSeq t) ∧ ∀ x, IsPosSimplex (QSeq t x) := fun t =>
    let hqt := baSeq_pos_simplex hn hp d β hq₀ t
    ⟨hqt, fun x => baQStep_pos_simplex hn d β hqt.1 x⟩
  have hQgap : ∀ t Q, (∀ x, IsSimplex (Q x)) →
      baFreeEnergy p d β Q (qSeq t) - baFreeEnergy p d β (QSeq t) (qSeq t) =
        ∑ x : Fin m, p x * klDiv (Q x) (QSeq t x) ∧
      0 ≤ ∑ x : Fin m, p x * klDiv (Q x) (QSeq t x) := by
    intro t Q hQ
    refine ⟨ba_Q_step_pythagorean hn hp d β (hpos t).1.1 hQ, ?_⟩
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (hp.1 x) (gibbs_kl_nonneg_and_eq_zero (hQ x) ((hpos t).2 x)).1
  have hqgap : ∀ t q, IsPosSimplex q →
      baFreeEnergy p d β (QSeq t) q - FSeq t = klDiv (qSeq (t + 1)) q ∧
      0 ≤ klDiv (qSeq (t + 1)) q ∧
      (klDiv (qSeq (t + 1)) q = 0 ↔ q = qSeq (t + 1)) := by
    intro t q hq
    have hqt1 := (hpos (t + 1)).1
    have hQpos : ∀ x y, 0 < QSeq t x y := fun x y => ((hpos t).2 x).1 y
    have hdiff := ba_q_step_pythagorean d β hQpos hq.1 hqt1.1
    have hgibbs := gibbs_kl_nonneg_and_eq_zero ⟨fun y => (hqt1.1 y).le, hqt1.2⟩ hq
    exact ⟨hdiff, hgibbs.1, ⟨fun hz => (hgibbs.2.mp hz).symm, fun heq => hgibbs.2.mpr heq.symm⟩⟩
  have hmono : ∀ t,
      FSeq t - FSeq (t + 1) =
        ∑ x : Fin m, p x * klDiv (QSeq t x) (QSeq (t + 1) x) +
        klDiv (qSeq (t + 2)) (qSeq (t + 1)) ∧
      FSeq (t + 1) ≤ FSeq t := by
    intro t
    have hQt_s : ∀ x, IsSimplex (QSeq t x) := fun x =>
      ⟨fun y => (((hpos t).2 x).1 y).le, ((hpos t).2 x).2⟩
    have h1 := (hQgap (t + 1) (QSeq t) hQt_s).1
    have h2 := (hqgap (t + 1) (qSeq (t + 1)) (hpos (t + 1)).1).1
    have hnn1 := (hQgap (t + 1) (QSeq t) hQt_s).2
    have hnn2 := (hqgap (t + 1) (qSeq (t + 1)) (hpos (t + 1)).1).2.1
    have heq : FSeq t - FSeq (t + 1) =
        ∑ x : Fin m, p x * klDiv (QSeq t x) (QSeq (t + 1) x) +
        klDiv (qSeq (t + 2)) (qSeq (t + 1)) := by
      change baFreeEnergy p d β (QSeq t) (qSeq (t + 1)) -
        baFreeEnergy p d β (QSeq (t + 1)) (qSeq (t + 2)) = _
      linarith
    exact ⟨heq, by linarith⟩
  have hCT : ∀ QStar qStar, (∀ x, IsSimplex (QStar x)) → qStar = baMarg p QStar →
      ∀ t, FSeq t - baFreeEnergy p d β QStar qStar ≤
        klDiv qStar (qSeq t) - klDiv qStar (qSeq (t + 1)) := by
    intro QStar qStar hQS hmarg t
    subst hmarg
    have hqstep := (hqgap t (qSeq t) (hpos t).1)
    have hQstep := (hQgap t QStar hQS).1
    have hmd := ba_marg_freeEnergy_diff hp d β hQS (hpos t).1.1
    have hdpi : klDiv (baMarg p QStar) (qSeq (t + 1)) ≤
        ∑ x : Fin m, p x * klDiv (QStar x) (QSeq t x) :=
      kl_convexity_dpi hp hQS (fun x y => ((hpos t).2 x).1 y) (hpos (t + 1)).1.1
    have hqstep1 : baFreeEnergy p d β (QSeq t) (qSeq t) - FSeq t = klDiv (qSeq (t + 1)) (qSeq t) := hqstep.1
    have hqstep2 : 0 ≤ klDiv (qSeq (t + 1)) (qSeq t) := hqstep.2.1
    linarith [hqstep1, hqstep2, hQstep, hmd, hdpi]
  have hrate : ∀ QStar qStar, (∀ x, IsSimplex (QStar x)) → qStar = baMarg p QStar →
      ∀ T : ℕ, 1 ≤ T →
        FSeq (T - 1) - baFreeEnergy p d β QStar qStar ≤ klDiv qStar q₀ / (T : ℝ) ∧
        ((∀ y, q₀ y = (n : ℝ)⁻¹) →
          FSeq (T - 1) - baFreeEnergy p d β QStar qStar ≤ Real.log (n : ℝ) / (T : ℝ)) := by
    intro QStar qStar hQS hmarg T hT
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
    have hmono_le : ∀ i j, i ≤ j → FSeq j ≤ FSeq i := by
      intro i j hij
      induction hij with
      | refl => exact le_rfl
      | @step k _ ih => exact (hmono k).2.trans ih
    have htel : ∑ t ∈ Finset.range T, (klDiv qStar (qSeq t) - klDiv qStar (qSeq (t + 1))) =
        klDiv qStar q₀ - klDiv qStar (qSeq T) := by
      have := Finset.sum_range_sub (fun t => klDiv qStar (qSeq t)) T
      have hneg : ∑ t ∈ Finset.range T, (klDiv qStar (qSeq t) - klDiv qStar (qSeq (t + 1))) =
          -(∑ t ∈ Finset.range T, (klDiv qStar (qSeq (t + 1)) - klDiv qStar (qSeq t))) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hneg, this]
      change -(klDiv qStar (qSeq T) - klDiv qStar q₀) = klDiv qStar q₀ - klDiv qStar (qSeq T)
      ring
    have hqS_simplex : IsSimplex qStar := by
      rw [hmarg]
      refine ⟨fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 x) ((hQS x).1 y), ?_⟩
      unfold baMarg
      rw [Finset.sum_comm]
      calc ∑ x : Fin m, ∑ y : Fin n, p x * QStar x y
          = ∑ x : Fin m, p x * ∑ y : Fin n, QStar x y :=
            Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ x : Fin m, p x := Finset.sum_congr rfl fun x _ => by rw [(hQS x).2, mul_one]
        _ = 1 := hp.2
    have hkl_end_nn : 0 ≤ klDiv qStar (qSeq T) :=
      (gibbs_kl_nonneg_and_eq_zero hqS_simplex (hpos T).1).1
    have hsum_le : (T : ℝ) * (FSeq (T - 1) - baFreeEnergy p d β QStar qStar) ≤
        klDiv qStar q₀ := by
      calc (T : ℝ) * (FSeq (T - 1) - baFreeEnergy p d β QStar qStar)
          = ∑ _t ∈ Finset.range T, (FSeq (T - 1) - baFreeEnergy p d β QStar qStar) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.range T, (FSeq t - baFreeEnergy p d β QStar qStar) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hle : t ≤ T - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp ht)
            linarith [hmono_le t (T - 1) hle]
        _ ≤ ∑ t ∈ Finset.range T, (klDiv qStar (qSeq t) - klDiv qStar (qSeq (t + 1))) :=
            Finset.sum_le_sum fun t _ => hCT QStar qStar hQS hmarg t
        _ = klDiv qStar q₀ - klDiv qStar (qSeq T) := htel
        _ ≤ klDiv qStar q₀ := by linarith
    have hbound1 : FSeq (T - 1) - baFreeEnergy p d β QStar qStar ≤ klDiv qStar q₀ / (T : ℝ) :=
      (le_div_iff₀ hTpos).mpr (by linarith)
    refine ⟨hbound1, ?_⟩
    intro hunif
    have hkl_le_log : klDiv qStar q₀ ≤ Real.log (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hterm : ∀ y : Fin n, klTerm (qStar y) (q₀ y) ≤ qStar y * Real.log (n : ℝ) := by
        intro y
        unfold klTerm
        rw [hunif y]
        by_cases h0 : qStar y = 0
        · simp [h0]
        · have hqp : 0 < qStar y := lt_of_le_of_ne (hqS_simplex.1 y) (Ne.symm h0)
          have hqle1 : qStar y ≤ 1 := by
            calc qStar y ≤ ∑ y' : Fin n, qStar y' :=
                  Finset.single_le_sum (fun y' _ => hqS_simplex.1 y') (Finset.mem_univ y)
              _ = 1 := hqS_simplex.2
          simp only [h0, ↓reduceIte]
          have hdiv : qStar y / (n : ℝ)⁻¹ = qStar y * (n : ℝ) := by rw [div_eq_mul_inv, inv_inv]
          rw [hdiv, Real.log_mul hqp.ne' hn_pos.ne']
          have hlog_np : Real.log (qStar y) ≤ 0 := Real.log_nonpos hqp.le hqle1
          nlinarith
      calc klDiv qStar q₀ ≤ ∑ y : Fin n, qStar y * Real.log (n : ℝ) :=
            Finset.sum_le_sum fun y _ => hterm y
        _ = (∑ y : Fin n, qStar y) * Real.log (n : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = Real.log (n : ℝ) := by rw [hqS_simplex.2, one_mul]
    exact hbound1.trans (div_le_div_of_nonneg_right hkl_le_log hTpos.le)
  have hfejer : ∀ QStar qStar, (∀ x, IsSimplex (QStar x)) → qStar = baMarg p QStar →
      (∀ t, baFreeEnergy p d β QStar qStar ≤ FSeq t) →
      ∀ t, klDiv qStar (qSeq (t + 1)) ≤ klDiv qStar (qSeq t) := by
    intro QStar qStar hQS hmarg hopt t
    linarith [hCT QStar qStar hQS hmarg t, hopt t]
  exact ⟨hpos, hQgap, hqgap, hmono, hCT, hrate, hfejer⟩

/-! ## Section 2: Finite Kraft–McMillan & Shannon Source-Coding Optimality -/

/-- A binary code `c : Fin n → List Bool` is prefix-free if no codeword prefixes another. -/
def IsPrefixFree {n : ℕ} (c : Fin n → List Bool) : Prop :=
  ∀ i j : Fin n, i ≠ j → ¬ List.IsPrefix (c i) (c j)

/-- A binary code `c : Fin n → List Bool` is uniquely decodable if concatenation is injective. -/
def IsUniquelyDecodable {n : ℕ} (c : Fin n → List Bool) : Prop :=
  ∀ xs ys : List (Fin n), xs.flatMap c = ys.flatMap c → xs = ys

/-- Binary Shannon entropy `H₂(p) = -∑ p_i log₂(p_i)` (with `0 log₂ 0 = 0`). -/
noncomputable def shannonH2 {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, if p i = 0 then 0 else p i * (Real.log (p i) / Real.log 2)

private lemma kraft_finset_prefix_free :
    ∀ k : ℕ, ∀ S : Finset (List Bool),
      (∑ l ∈ S, l.length) ≤ k →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ List.IsPrefix a b) →
      ∑ l ∈ S, (2 : ℝ)⁻¹ ^ l.length ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro S hlen hpf
    by_cases hnil : ([] : List Bool) ∈ S
    · have hS : S = {[]} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hne
          exact hpf [] hnil x hx (Ne.symm hne) (List.nil_prefix)
        · rintro rfl; exact hnil
      rw [hS]
      simp
    · have hS : S = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        have hxlen : x.length ≤ 0 :=
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx).trans hlen
        have : x = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hxlen)
        exact hnil (this ▸ hx)
      rw [hS]
      simp
  | succ k ih =>
    intro S hlen hpf
    by_cases hnil : ([] : List Bool) ∈ S
    · have hS : S = {[]} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hne
          exact hpf [] hnil x hx (Ne.symm hne) (List.nil_prefix)
        · rintro rfl; exact hnil
      rw [hS]
      simp
    · let S0 : Finset (List Bool) := S.filterMap (fun l => match l with
        | false :: t => some t | _ => none) (by
        intro a b c ha hb
        cases a with
        | nil => simp at ha
        | cons x xs =>
          cases x <;> cases b with
          | nil => simp at ha hb
          | cons y ys => cases y <;> simp_all)
      let S1 : Finset (List Bool) := S.filterMap (fun l => match l with
        | true :: t => some t | _ => none) (by
        intro a b c ha hb
        cases a with
        | nil => simp at ha
        | cons x xs =>
          cases x <;> cases b with
          | nil => simp at ha hb
          | cons y ys => cases y <;> simp_all)
      have hmem0 : ∀ t, t ∈ S0 ↔ (false :: t) ∈ S := by
        intro t
        simp only [S0, Finset.mem_filterMap]
        constructor
        · rintro ⟨l, hl, heq⟩
          cases l with
          | nil => simp at heq
          | cons x xs => cases x <;> simp_all
        · intro ht; exact ⟨false :: t, ht, rfl⟩
      have hmem1 : ∀ t, t ∈ S1 ↔ (true :: t) ∈ S := by
        intro t
        simp only [S1, Finset.mem_filterMap]
        constructor
        · rintro ⟨l, hl, heq⟩
          cases l with
          | nil => simp at heq
          | cons x xs => cases x <;> simp_all
        · intro ht; exact ⟨true :: t, ht, rfl⟩
      have hS_eq : S = (S0.image (List.cons false)) ∪ (S1.image (List.cons true)) := by
        ext l
        simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · intro hl
          cases l with
          | nil => exact absurd hl hnil
          | cons b t =>
            cases b
            · left; exact ⟨t, (hmem0 t).mpr hl, rfl⟩
            · right; exact ⟨t, (hmem1 t).mpr hl, rfl⟩
        · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
          · exact (hmem0 t).mp ht
          · exact (hmem1 t).mp ht
      have hdisj : Disjoint (S0.image (List.cons false)) (S1.image (List.cons true)) := by
        rw [Finset.disjoint_left]
        rintro l hl0 hl1
        simp only [Finset.mem_image] at hl0 hl1
        rcases hl0 with ⟨t0, _, rfl⟩
        rcases hl1 with ⟨t1, _, heq⟩
        simp at heq
      have hsum_len : (∑ t ∈ S0, (t.length + 1)) + (∑ t ∈ S1, (t.length + 1)) =
          ∑ l ∈ S, l.length := by
        conv_rhs => rw [hS_eq]
        rw [Finset.sum_union hdisj,
            Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
            Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
        simp [List.length_cons]
      have hsum_w : ∑ l ∈ S, (2 : ℝ)⁻¹ ^ l.length =
          (2 : ℝ)⁻¹ * (∑ t ∈ S0, (2 : ℝ)⁻¹ ^ t.length) +
          (2 : ℝ)⁻¹ * (∑ t ∈ S1, (2 : ℝ)⁻¹ ^ t.length) := by
        conv_lhs => rw [hS_eq]
        rw [Finset.sum_union hdisj,
            Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
            Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
        rw [Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun t _ => by simp [List.length_cons, pow_succ']
      have hlen0 : ∑ t ∈ S0, t.length ≤ k := by
        by_cases h0 : S0.Nonempty
        · have hlt : ∑ t ∈ S0, t.length < ∑ t ∈ S0, (t.length + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
            exact Nat.lt_add_of_pos_right h0.card_pos
          omega
        · simp [Finset.not_nonempty_iff_eq_empty.mp h0]
      have hlen1 : ∑ t ∈ S1, t.length ≤ k := by
        by_cases h1 : S1.Nonempty
        · have hlt : ∑ t ∈ S1, t.length < ∑ t ∈ S1, (t.length + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
            exact Nat.lt_add_of_pos_right h1.card_pos
          omega
        · simp [Finset.not_nonempty_iff_eq_empty.mp h1]
      have hpf0 : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → ¬ List.IsPrefix a b := by
        intro a ha b hb hne hp
        exact hpf (false :: a) ((hmem0 a).mp ha) (false :: b) ((hmem0 b).mp hb)
          (fun h => hne (List.cons.inj h).2)
          (by rcases hp with ⟨r, hr⟩; exact ⟨r, by simp [hr]⟩)
      have hpf1 : ∀ a ∈ S1, ∀ b ∈ S1, a ≠ b → ¬ List.IsPrefix a b := by
        intro a ha b hb hne hp
        exact hpf (true :: a) ((hmem1 a).mp ha) (true :: b) ((hmem1 b).mp hb)
          (fun h => hne (List.cons.inj h).2)
          (by rcases hp with ⟨r, hr⟩; exact ⟨r, by simp [hr]⟩)
      have hb0 := ih S0 hlen0 hpf0
      have hb1 := ih S1 hlen1 hpf1
      linarith

private lemma kraft_prefix_free {n : ℕ} {c : Fin n → List Bool} (hpf : IsPrefixFree c) :
    ∑ i : Fin n, (2 : ℝ)⁻¹ ^ (c i).length ≤ 1 := by
  have hinj : Function.Injective c := by
    intro i j heq
    by_contra hne
    exact hpf i j hne (heq ▸ List.prefix_refl (c i))
  let S : Finset (List Bool) := Finset.univ.image c
  have hS_pf : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ List.IsPrefix a b := by
    rintro a ha b hb hne
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    rcases ha with ⟨i, rfl⟩
    rcases hb with ⟨j, rfl⟩
    exact hpf i j (fun h => hne (congrArg c h))
  have hsum : ∑ i : Fin n, (2 : ℝ)⁻¹ ^ (c i).length = ∑ l ∈ S, (2 : ℝ)⁻¹ ^ l.length :=
    (Finset.sum_image (f := fun l : List Bool => (2 : ℝ)⁻¹ ^ l.length) (fun i _ j _ h => hinj h)).symm
  rw [hsum]
  exact kraft_finset_prefix_free (∑ l ∈ S, l.length) S le_rfl hS_pf

private lemma card_lists_length_eq :
    ∀ l : ℕ, ∀ S : Finset (List Bool),
      (∀ x ∈ S, x.length = l) → S.card ≤ 2 ^ l := by
  intro l
  induction l with
  | zero =>
    intro S hlen
    have hsub : S ⊆ {[]} := by
      intro x hx
      simp [List.eq_nil_of_length_eq_zero (hlen x hx)]
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ l ih =>
    intro S hlen
    let S0 : Finset (List Bool) := S.filterMap (fun s => match s with
      | false :: t => some t | _ => none) (by
      intro a b c ha hb
      cases a with
      | nil => simp at ha
      | cons x xs =>
        cases x <;> cases b with
        | nil => simp at ha hb
        | cons y ys => cases y <;> simp_all)
    let S1 : Finset (List Bool) := S.filterMap (fun s => match s with
      | true :: t => some t | _ => none) (by
      intro a b c ha hb
      cases a with
      | nil => simp at ha
      | cons x xs =>
        cases x <;> cases b with
        | nil => simp at ha hb
        | cons y ys => cases y <;> simp_all)
    have hmem0 : ∀ t, t ∈ S0 ↔ (false :: t) ∈ S := by
      intro t
      simp only [S0, Finset.mem_filterMap]
      constructor
      · rintro ⟨s, hs, heq⟩
        cases s with
        | nil => simp at heq
        | cons x xs => cases x <;> simp_all
      · intro ht; exact ⟨false :: t, ht, rfl⟩
    have hmem1 : ∀ t, t ∈ S1 ↔ (true :: t) ∈ S := by
      intro t
      simp only [S1, Finset.mem_filterMap]
      constructor
      · rintro ⟨s, hs, heq⟩
        cases s with
        | nil => simp at heq
        | cons x xs => cases x <;> simp_all
      · intro ht; exact ⟨true :: t, ht, rfl⟩
    have hsub : S ⊆ (S0.image (List.cons false)) ∪ (S1.image (List.cons true)) := by
      intro s hs
      simp only [Finset.mem_union, Finset.mem_image]
      cases s with
      | nil => have := hlen [] hs; simp at this
      | cons b t =>
        cases b
        · left; exact ⟨t, (hmem0 t).mpr hs, rfl⟩
        · right; exact ⟨t, (hmem1 t).mpr hs, rfl⟩
    have h0 : S0.card ≤ 2 ^ l := ih S0 (fun t ht => by
      have := hlen (false :: t) ((hmem0 t).mp ht); simp at this; exact this)
    have h1 : S1.card ≤ 2 ^ l := ih S1 (fun t ht => by
      have := hlen (true :: t) ((hmem1 t).mp ht); simp at this; exact this)
    calc S.card ≤ ((S0.image (List.cons false)) ∪ (S1.image (List.cons true))).card :=
          Finset.card_le_card hsub
      _ ≤ (S0.image (List.cons false)).card + (S1.image (List.cons true)).card :=
          Finset.card_union_le _ _
      _ ≤ S0.card + S1.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 ^ l + 2 ^ l := Nat.add_le_add h0 h1
      _ = 2 ^ (l + 1) := by ring

private lemma one_add_pow_ge_quad {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    1 + (k : ℝ) * δ + ((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (1 + (k : ℝ) * δ + ((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 2) * (1 + δ) ≤
        (1 + δ) ^ (k + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hdiff : ((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 3 ≥ 0 := by
      have hk1 : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
        cases k with
        | zero => simp
        | succ m =>
          push_cast
          have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
      exact mul_nonneg (by linarith) (pow_nonneg hδ 3)
    push_cast
    nlinarith [h1, hdiff]

private lemma kraft_mcmillan {n : ℕ} {c : Fin n → List Bool} (hud : IsUniquelyDecodable c) :
    ∑ i : Fin n, (2 : ℝ)⁻¹ ^ (c i).length ≤ 1 := by
  set S : ℝ := ∑ i : Fin n, (2 : ℝ)⁻¹ ^ (c i).length
  let M : ℕ := Finset.univ.sup fun i => (c i).length
  have hpow_bound : ∀ k : ℕ, S ^ k ≤ (k * M + 1 : ℝ) := by
    intro k
    let enc : (Fin k → Fin n) → List Bool := fun a => (List.ofFn a).flatMap c
    have henc_inj : Function.Injective enc := by
      intro a b hab
      have hlist : List.ofFn a = List.ofFn b := hud _ _ hab
      funext j
      have := congrArg (fun l => l[j.val]?) hlist
      simp [j.isLt] at this
      exact this
    have henc_len : ∀ a : Fin k → Fin n, (enc a).length = ∑ j : Fin k, (c (a j)).length := by
      intro a
      simp only [enc, List.length_flatMap, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    have henc_le : ∀ a : Fin k → Fin n, (enc a).length ≤ k * M := by
      intro a
      rw [henc_len]
      calc ∑ j : Fin k, (c (a j)).length
          ≤ ∑ _j : Fin k, M :=
            Finset.sum_le_sum fun j _ => Finset.le_sup (f := fun i => (c i).length) (Finset.mem_univ (a j))
        _ = k * M := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have hpow_eq : S ^ k = ∑ a : Fin k → Fin n, (2 : ℝ)⁻¹ ^ (enc a).length := by
      calc S ^ k = ∏ _j : Fin k, ∑ i : Fin n, (2 : ℝ)⁻¹ ^ (c i).length := by
            rw [Finset.prod_const, Finset.card_fin]
        _ = ∑ a : Fin k → Fin n, ∏ j : Fin k, (2 : ℝ)⁻¹ ^ (c (a j)).length := by
            rw [Fintype.prod_sum]
        _ = ∑ a : Fin k → Fin n, (2 : ℝ)⁻¹ ^ (enc a).length := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [henc_len, ← Finset.prod_pow_eq_pow_sum]
    rw [hpow_eq]
    have hgroup : ∑ a : Fin k → Fin n, (2 : ℝ)⁻¹ ^ (enc a).length =
        ∑ l ∈ Finset.range (k * M + 1),
          ((Finset.univ.filter fun a : Fin k → Fin n => (enc a).length = l).card : ℝ) *
            (2 : ℝ)⁻¹ ^ l := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun a => (enc a).length)
        (t := Finset.range (k * M + 1)) (fun a _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (henc_le a)))]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hconst : ∑ a ∈ Finset.univ.filter (fun a : Fin k → Fin n => (enc a).length = l),
          (2 : ℝ)⁻¹ ^ (enc a).length =
          ∑ _a ∈ Finset.univ.filter (fun a : Fin k → Fin n => (enc a).length = l),
            (2 : ℝ)⁻¹ ^ l :=
        Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hgroup]
    calc ∑ l ∈ Finset.range (k * M + 1),
          ((Finset.univ.filter fun a : Fin k → Fin n => (enc a).length = l).card : ℝ) *
            (2 : ℝ)⁻¹ ^ l
        ≤ ∑ l ∈ Finset.range (k * M + 1), (2 ^ l : ℝ) * (2 : ℝ)⁻¹ ^ l := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hcard : (Finset.univ.filter fun a : Fin k → Fin n => (enc a).length = l).card ≤ 2 ^ l := by
            let img := (Finset.univ.filter fun a : Fin k → Fin n => (enc a).length = l).image enc
            have heq : img.card = (Finset.univ.filter fun a : Fin k → Fin n => (enc a).length = l).card :=
              Finset.card_image_of_injective _ henc_inj
            rw [← heq]
            exact card_lists_length_eq l img (fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
              exact (Finset.mem_filter.mp ha).2)
          have hcard_r : ((Finset.univ.filter fun a : Fin k → Fin n => (enc a).length = l).card : ℝ) ≤
              (2 ^ l : ℝ) := by exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcard_r (pow_nonneg (by norm_num) l)
      _ = ∑ _l ∈ Finset.range (k * M + 1), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← mul_pow]; norm_num
      _ = (k * M + 1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; ring
  by_contra hgt
  push_neg at hgt
  set δ : ℝ := S - 1 with hδ_def
  have hδ : 0 < δ := by linarith
  have hSeq : S = 1 + δ := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * (M : ℝ) + 4) / δ ^ 2 + 2)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by
    have : 0 ≤ (2 * (M : ℝ) + 4) / δ ^ 2 := div_nonneg (by positivity) (sq_nonneg δ)
    linarith
  have hquad : 1 + (k : ℝ) * δ + ((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 2 ≤ S ^ k := by
    rw [hSeq]; exact one_add_pow_ge_quad hδ.le k
  have hupp := hpow_bound k
  have hcontr : (k : ℝ) * (M : ℝ) + 1 < ((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 2 := by
    have hksub : (2 * (M : ℝ) + 4) / δ ^ 2 < (k : ℝ) - 1 := by linarith
    have hmul := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hksub
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    nlinarith
  nlinarith

/-- **Theorem 2 (Finite Kraft–McMillan & Shannon Source-Coding Optimality)**:
    Combines prefix-free Kraft inequality (first-bit induction), full Kraft–McMillan inequality
    for all uniquely decodable binary codes, Shannon's `H₂(p)` lower bound for arbitrary
    Kraft-feasible real lengths (with exact equality iff), and Shannon–Fano integer ceiling
    `ℓ_i = ⌈-log₂ p_i⌉₊` strict upper bound `< H₂(p) + 1`. -/
theorem kraft_shannon_source_coding_optimality {n : ℕ} :
    -- (a) Kraft inequality for prefix-free binary codes
    (∀ c : Fin n → List Bool, IsPrefixFree c →
      ∑ i : Fin n, (2 : ℝ)⁻¹ ^ (c i).length ≤ 1) ∧
    -- (b) Kraft–McMillan inequality for all uniquely decodable binary codes
    (∀ c : Fin n → List Bool, IsUniquelyDecodable c →
      ∑ i : Fin n, (2 : ℝ)⁻¹ ^ (c i).length ≤ 1) ∧
    -- (c) Shannon lower bound for any Kraft-feasible real lengths (with exact equality iff)
    (∀ p ℓ : Fin n → ℝ, IsSimplex p →
      ∑ i : Fin n, (2 : ℝ) ^ (-ℓ i) ≤ 1 →
      shannonH2 p ≤ ∑ i : Fin n, p i * ℓ i ∧
      (∑ i : Fin n, p i * ℓ i = shannonH2 p ↔
        ∑ i : Fin n, (2 : ℝ) ^ (-ℓ i) = 1 ∧ ∀ i, p i = (2 : ℝ) ^ (-ℓ i))) ∧
    -- (d) Shannon–Fano ceiling upper bound for any positive simplex
    (∀ p : Fin n → ℝ, IsPosSimplex p →
      let ℓ : Fin n → ℕ := fun i => Nat.ceil (-Real.log (p i) / Real.log 2)
      ∑ i : Fin n, (2 : ℝ)⁻¹ ^ ℓ i ≤ 1 ∧
      ∑ i : Fin n, p i * (ℓ i : ℝ) < shannonH2 p + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨fun _ h => kraft_prefix_free h, fun _ h => kraft_mcmillan h, ?_, ?_⟩
  · intro p ℓ hp hkraft
    have hn_pos : 0 < n := by
      by_contra h0
      have : n = 0 := Nat.eq_zero_of_not_pos h0
      subst this
      have := hp.2; simp at this
    have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    let Z : ℝ := ∑ i : Fin n, (2 : ℝ) ^ (-ℓ i)
    have hZ_pos : 0 < Z :=
      Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (by norm_num) _) Finset.univ_nonempty
    let q : Fin n → ℝ := fun i => (2 : ℝ) ^ (-ℓ i) / Z
    have hq : IsPosSimplex q := by
      refine ⟨fun i => div_pos (Real.rpow_pos_of_pos (by norm_num) _) hZ_pos, ?_⟩
      change ∑ i : Fin n, (2 : ℝ) ^ (-ℓ i) / Z = 1
      rw [← Finset.sum_div]
      exact div_self hZ_pos.ne'
    have hdecomp : ∑ i : Fin n, p i * ℓ i - shannonH2 p =
        (klDiv p q - Real.log Z) / Real.log 2 := by
      unfold shannonH2 klDiv klTerm
      have hlogZ : Real.log Z = ∑ i : Fin n, p i * Real.log Z := by
        rw [← Finset.sum_mul, hp.2, one_mul]
      rw [sub_neg_eq_add, hlogZ, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h0 : p i = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hpip : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm h0)
        have hqpos := hq.1 i
        have hlogq : Real.log (q i) = -ℓ i * Real.log 2 - Real.log Z := by
          dsimp [q]
          rw [Real.log_div (Real.rpow_pos_of_pos (by norm_num) _).ne' hZ_pos.ne',
              Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        rw [Real.log_div hpip.ne' hqpos.ne', hlogq]
        field_simp [hlog2.ne']
        ring
    have hgibbs := gibbs_kl_nonneg_and_eq_zero hp hq
    have hlogZ_np : Real.log Z ≤ 0 := Real.log_nonpos hZ_pos.le hkraft
    have hdiff_nn : 0 ≤ ∑ i : Fin n, p i * ℓ i - shannonH2 p := by
      rw [hdecomp]
      exact div_nonneg (by linarith [hgibbs.1, hlogZ_np]) hlog2.le
    refine ⟨by linarith, ?_, ?_⟩
    · intro heq
      have hz : (klDiv p q - Real.log Z) / Real.log 2 = 0 := by linarith
      have hnum : klDiv p q - Real.log Z = 0 := (div_eq_zero_iff.mp hz).resolve_right hlog2.ne'
      have hkl0 : klDiv p q = 0 := by linarith [hgibbs.1, hlogZ_np]
      have hlogZ0 : Real.log Z = 0 := by linarith
      have hZ1 : Z = 1 := by
        have := congrArg Real.exp hlogZ0
        rwa [Real.exp_log hZ_pos, Real.exp_zero] at this
      have hpq : p = q := hgibbs.2.mp hkl0
      refine ⟨hZ1, fun i => ?_⟩
      have hi := congrFun hpq i
      simpa [q, hZ1] using hi
    · rintro ⟨hZ1, hpℓ⟩
      have hpq : p = q := funext fun i => by change p i = (2 : ℝ) ^ (-ℓ i) / ∑ j : Fin n, (2 : ℝ) ^ (-ℓ j); rw [hZ1, div_one]; exact hpℓ i
      have hkl0 : klDiv p q = 0 := hgibbs.2.mpr hpq
      have hlogZ0 : Real.log Z = 0 := by change Real.log (∑ i : Fin n, (2 : ℝ) ^ (-ℓ i)) = 0; rw [hZ1, Real.log_one]
      change ∑ i : Fin n, p i * ℓ i = shannonH2 p
      have hzero : (klDiv p q - Real.log Z) / Real.log 2 = 0 := by rw [hkl0, hlogZ0]; ring
      linarith [hdecomp, hzero]
  · intro p hp
    intro ℓ
    have hn_pos : 0 < n := by
      by_contra h0
      have : n = 0 := Nat.eq_zero_of_not_pos h0
      subst this
      have := hp.2; simp at this
    have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    have hnonneg : ∀ i : Fin n, 0 ≤ -Real.log (p i) / Real.log 2 := by
      intro i
      have hple1 : p i ≤ 1 := by
        calc p i ≤ ∑ j : Fin n, p j :=
              Finset.single_le_sum (fun j _ => (hp.1 j).le) (Finset.mem_univ i)
          _ = 1 := hp.2
      have := Real.log_nonpos (hp.1 i).le hple1
      exact div_nonneg (by linarith) hlog2.le
    have hkraft_sf : ∑ i : Fin n, (2 : ℝ)⁻¹ ^ ℓ i ≤ 1 := by
      calc ∑ i : Fin n, (2 : ℝ)⁻¹ ^ ℓ i
          ≤ ∑ i : Fin n, p i := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hceil : -Real.log (p i) / Real.log 2 ≤ (ℓ i : ℝ) := Nat.le_ceil _
            have hmul : -Real.log (p i) ≤ (ℓ i : ℝ) * Real.log 2 :=
              (div_le_iff₀ hlog2).mp hceil
            have hexp : Real.exp (-(ℓ i : ℝ) * Real.log 2) ≤ Real.exp (Real.log (p i)) :=
              Real.exp_le_exp.mpr (by linarith)
            rw [Real.exp_log (hp.1 i)] at hexp
            have hpow : (2 : ℝ)⁻¹ ^ ℓ i = Real.exp (-(ℓ i : ℝ) * Real.log 2) := by
              rw [show (2 : ℝ)⁻¹ ^ ℓ i = (2 : ℝ) ^ (-(ℓ i : ℝ)) by
                rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]]
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
              ring_nf
            rw [hpow]
            exact hexp
        _ = 1 := hp.2
    have hupp : ∑ i : Fin n, p i * (ℓ i : ℝ) < shannonH2 p + 1 := by
      have hsh : shannonH2 p = ∑ i : Fin n, p i * (-Real.log (p i) / Real.log 2) := by
        unfold shannonH2
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [(hp.1 i).ne']
        ring
      rw [hsh]
      calc ∑ i : Fin n, p i * (ℓ i : ℝ)
          < ∑ i : Fin n, p i * (-Real.log (p i) / Real.log 2 + 1) := by
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
            exact mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (hnonneg i)) (hp.1 i)
        _ = ∑ i : Fin n, p i * (-Real.log (p i) / Real.log 2) + ∑ i : Fin n, p i := by
            simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
        _ = ∑ i : Fin n, p i * (-Real.log (p i) / Real.log 2) + 1 := by rw [hp.2]
    exact ⟨hkraft_sf, hupp⟩

/-! ## Section 3: Lloyd–Max Optimal Scalar Quantization & Bennett `Δ²/12` Law -/

/-- Weighted 1D quantization mean-squared error (sum of squared errors). -/
def quantMSE {m K : ℕ} (w x : Fin m → ℝ) (a : Fin m → Fin K) (c : Fin K → ℝ) : ℝ :=
  ∑ i : Fin m, w i * (x i - c (a i)) ^ 2

/-- Cluster weight `W_k = ∑_{i : a i = k} w_i`. -/
def clusterWt {m K : ℕ} (w : Fin m → ℝ) (a : Fin m → Fin K) (k : Fin K) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => a i = k), w i

/-- Cluster centroid update (keeping `c_old k` if cluster `k` has zero weight). -/
noncomputable def clusterCentroid {m K : ℕ} (w x : Fin m → ℝ)
    (a : Fin m → Fin K) (cOld : Fin K → ℝ) (k : Fin K) : ℝ :=
  if 0 < clusterWt w a k then
    (∑ i ∈ Finset.univ.filter (fun i => a i = k), w i * x i) / clusterWt w a k
  else cOld k

/-- **Theorem 3a (Voronoi Midpoint Threshold `iff`)**. -/
theorem voronoi_midpoint_iff {c₀ c₁ x : ℝ} (hc : c₀ < c₁) :
    ((x - c₀) ^ 2 ≤ (x - c₁) ^ 2 ↔ x ≤ (c₀ + c₁) / 2) ∧
    ((x - c₀) ^ 2 = (x - c₁) ^ 2 ↔ x = (c₀ + c₁) / 2) ∧
    ((x - c₀) ^ 2 < (x - c₁) ^ 2 ↔ x < (c₀ + c₁) / 2) := by
  have hd : 0 < c₁ - c₀ := by linarith
  have hid : (x - c₁) ^ 2 - (x - c₀) ^ 2 = 2 * (c₁ - c₀) * ((c₀ + c₁) / 2 - x) := by ring
  refine ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩,
          ⟨fun h => by nlinarith, fun h => by nlinarith⟩,
          ⟨fun h => by nlinarith, fun h => by nlinarith⟩⟩

/-- **Theorem 3b (Centroid Pythagorean MSE Split in Any Real Inner Product Space)**. -/
theorem centroid_pythagorean_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (w : Fin m → ℝ) (x : Fin m → E)
    (hW : 0 < ∑ i : Fin m, w i) (c : E) :
    let W := ∑ i : Fin m, w i
    let μ := W⁻¹ • ∑ i : Fin m, w i • x i
    (∑ i : Fin m, w i * ‖x i - c‖ ^ 2 =
      ∑ i : Fin m, w i * ‖x i - μ‖ ^ 2 + W * ‖μ - c‖ ^ 2) ∧
    (∑ i : Fin m, w i * ‖x i - μ‖ ^ 2 ≤ ∑ i : Fin m, w i * ‖x i - c‖ ^ 2) ∧
    (∑ i : Fin m, w i * ‖x i - c‖ ^ 2 = ∑ i : Fin m, w i * ‖x i - μ‖ ^ 2 ↔ c = μ) := by
  intro W μ
  have hsum_zero : ∑ i : Fin m, w i • (x i - μ) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    dsimp [μ, W]
    rw [smul_smul, mul_inv_cancel₀ hW.ne', one_smul, sub_self]
  have hcross : ∑ i : Fin m, w i * inner ℝ (x i - μ) (μ - c) = 0 := by
    calc ∑ i : Fin m, w i * inner ℝ (x i - μ) (μ - c)
        = ∑ i : Fin m, inner ℝ (w i • (x i - μ)) (μ - c) :=
          Finset.sum_congr rfl fun i _ => (real_inner_smul_left _ _ _).symm
      _ = inner ℝ (∑ i : Fin m, w i • (x i - μ)) (μ - c) := (sum_inner _ _ _).symm
      _ = inner ℝ (0 : E) (μ - c) := by rw [hsum_zero]
      _ = 0 := inner_zero_left _
  have hpyth : ∑ i : Fin m, w i * ‖x i - c‖ ^ 2 =
      ∑ i : Fin m, w i * ‖x i - μ‖ ^ 2 + W * ‖μ - c‖ ^ 2 := by
    have hsplit : ∀ i : Fin m, w i * ‖x i - c‖ ^ 2 =
        w i * ‖x i - μ‖ ^ 2 + 2 * (w i * inner ℝ (x i - μ) (μ - c)) + w i * ‖μ - c‖ ^ 2 := by
      intro i
      have hvec : x i - c = (x i - μ) + (μ - c) := by abel
      rw [hvec, norm_add_sq_real]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
    rw [← Finset.sum_mul]
  refine ⟨hpyth, by nlinarith [sq_nonneg ‖μ - c‖], ?_, ?_⟩
  · intro heq
    have hz : ‖μ - c‖ ^ 2 = 0 := by nlinarith
    have hnorm0 : ‖μ - c‖ = 0 := sq_eq_zero_iff.mp hz
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  · rintro rfl
    simp

/-- **Theorem 3c (Lloyd–Max Alternating Descent & Bennett `Δ²/12` Uniform Quantization Law)**. -/
theorem lloyd_max_optimal_quantization :
    -- (a) Exact Lloyd step descent and squared-shift drop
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
    -- (b) Monotone trajectory over all iterations t
    (∀ {m K : ℕ} (w x : Fin m → ℝ) (_hw : ∀ i, 0 ≤ w i)
      (a : ℕ → Fin m → Fin K) (c : ℕ → Fin K → ℝ),
      (∀ t i k, (x i - c t (a (t + 1) i)) ^ 2 ≤ (x i - c t k) ^ 2) →
      (∀ t, c (t + 1) = clusterCentroid w x (a (t + 1)) (c t)) →
      ∀ t, 0 ≤ quantMSE w x (a t) (c t) ∧
        quantMSE w x (a (t + 1)) (c (t + 1)) ≤ quantMSE w x (a t) (c t)) ∧
    -- (c) Single-bin Bennett MSE law & midpoint optimality
    (∀ u Δ c : ℝ, 0 < Δ →
      let mid := u + Δ / 2
      (∫ t in u..(u + Δ), (t - c) ^ 2 = Δ ^ 3 / 12 + Δ * (c - mid) ^ 2) ∧
      (Δ⁻¹ * ∫ t in u..(u + Δ), (t - mid) ^ 2 = Δ ^ 2 / 12)) ∧
    -- (d) Full-interval [a, b] K-bin Bennett / Panter–Dite Δ²/12 law
    (∀ (a b : ℝ) (K : ℕ), a < b → 1 ≤ K →
      let Δ := (b - a) / (K : ℝ)
      (∑ k : Fin K,
        ∫ t in (a + (k.val : ℝ) * Δ)..(a + ((k.val : ℝ) + 1) * Δ),
          (t - (a + ((k.val : ℝ) + 1 / 2) * Δ)) ^ 2 = (b - a) * Δ ^ 2 / 12) ∧
      ((b - a)⁻¹ * ∑ k : Fin K,
        ∫ t in (a + (k.val : ℝ) * Δ)..(a + ((k.val : ℝ) + 1) * Δ),
          (t - (a + ((k.val : ℝ) + 1 / 2) * Δ)) ^ 2 = Δ ^ 2 / 12) ∧
      (Δ ^ 2 / 12 = (b - a) ^ 2 / (12 * (K : ℝ) ^ 2))) := by
  have hstep : ∀ {m K : ℕ} (w x : Fin m → ℝ) (_hw : ∀ i, 0 ≤ w i)
      (a a' : Fin m → Fin K) (c : Fin K → ℝ),
      (∀ i k, (x i - c (a' i)) ^ 2 ≤ (x i - c k) ^ 2) →
      let c' := clusterCentroid w x a' c
      quantMSE w x a' c ≤ quantMSE w x a c ∧
      quantMSE w x a' c' + ∑ k : Fin K, clusterWt w a' k * (c' k - c k) ^ 2 =
        quantMSE w x a' c ∧
      quantMSE w x a' c' ≤ quantMSE w x a c ∧
      ((∃ k : Fin K, 0 < clusterWt w a' k ∧ c' k ≠ c k) →
        quantMSE w x a' c' < quantMSE w x a c) := by
    intro m K w x hw a a' c hassign c'
    have h1 : quantMSE w x a' c ≤ quantMSE w x a c :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hassign i (a i)) (hw i)
    have hcluster : ∀ k : Fin K,
        (∑ i ∈ Finset.univ.filter (fun i => a' i = k), w i * (x i - c' k) ^ 2) +
        clusterWt w a' k * (c' k - c k) ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i => a' i = k), w i * (x i - c k) ^ 2 := by
      intro k
      by_cases hk : 0 < clusterWt w a' k
      · have hck : c' k =
            (∑ i ∈ Finset.univ.filter (fun i => a' i = k), w i * x i) / clusterWt w a' k := by
          simp [c', clusterCentroid, hk]
        have hcross : ∑ i ∈ Finset.univ.filter (fun i => a' i = k), w i * (x i - c' k) = 0 := by
          have : ∑ i ∈ Finset.univ.filter (fun i => a' i = k), w i * (x i - c' k) =
              (∑ i ∈ Finset.univ.filter (fun i => a' i = k), w i * x i) -
              clusterWt w a' k * c' k := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
          rw [this, hck, mul_div_cancel₀ _ hk.ne', sub_self]
        have hexpand : ∀ i ∈ Finset.univ.filter (fun i => a' i = k),
            w i * (x i - c k) ^ 2 =
            w i * (x i - c' k) ^ 2 + 2 * (c' k - c k) * (w i * (x i - c' k)) +
            w i * (c' k - c k) ^ 2 := fun _ _ => by ring
        rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, hcross, mul_zero, add_zero, ← Finset.sum_mul]
        rfl
      · have hw0 : clusterWt w a' k = 0 :=
          le_antisymm (le_of_not_gt hk) (Finset.sum_nonneg fun i _ => hw i)
        have hck : c' k = c k := by simp [c', clusterCentroid, hk]
        rw [hck, hw0]; ring
    have hsum_eq : quantMSE w x a' c' + ∑ k : Fin K, clusterWt w a' k * (c' k - c k) ^ 2 =
        quantMSE w x a' c := by
      have hf : ∀ f : Fin K → ℝ,
          ∑ i : Fin m, w i * (x i - f (a' i)) ^ 2 =
          ∑ k : Fin K, ∑ i ∈ Finset.univ.filter (fun i => a' i = k), w i * (x i - f k) ^ 2 := by
        intro f
        rw [← Finset.sum_fiberwise_of_maps_to (g := a') (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      unfold quantMSE
      rw [hf c', hf c, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => hcluster k
    have hpen_nn : 0 ≤ ∑ k : Fin K, clusterWt w a' k * (c' k - c k) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (Finset.sum_nonneg fun i _ => hw i) (sq_nonneg _)
    refine ⟨h1, hsum_eq, by linarith, ?_⟩
    rintro ⟨k, hkpos, hkne⟩
    have hpen_pos : 0 < ∑ j : Fin K, clusterWt w a' j * (c' j - c j) ^ 2 :=
      Finset.sum_pos' (fun j _ => mul_nonneg (Finset.sum_nonneg fun i _ => hw i) (sq_nonneg _))
        ⟨k, Finset.mem_univ k, mul_pos hkpos (sq_pos_of_ne_zero (sub_ne_zero.mpr hkne))⟩
    linarith
  have hsingle : ∀ u Δ c : ℝ, 0 < Δ →
      let mid := u + Δ / 2
      (∫ t in u..(u + Δ), (t - c) ^ 2 = Δ ^ 3 / 12 + Δ * (c - mid) ^ 2) ∧
      (Δ⁻¹ * ∫ t in u..(u + Δ), (t - mid) ^ 2 = Δ ^ 2 / 12) := by
    intro u Δ c hΔ mid
    have hint : ∀ c' : ℝ,
        ∫ t in u..(u + Δ), (t - c') ^ 2 = Δ ^ 3 / 12 + Δ * (c' - (u + Δ / 2)) ^ 2 := by
      intro c'
      have hderiv : ∀ t ∈ Set.uIcc u (u + Δ),
          HasDerivAt (fun s => (s - c') ^ 3 / 3) ((t - c') ^ 2) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => s - c') 1 t := (hasDerivAt_id t).sub_const c'
        have h2 : HasDerivAt (fun s : ℝ => (s - c') ^ 3) (3 * (t - c') ^ 2 * 1) t := h1.pow 3
        convert h2.div_const 3 using 1
        ring
      have hcont : Continuous (fun t : ℝ => (t - c') ^ 2) := (continuous_id.sub continuous_const).pow 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
      ring
    refine ⟨hint c, ?_⟩
    have hm := hint mid
    simp only [mid, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero] at hm
    rw [hm]
    field_simp [hΔ.ne']
  refine ⟨@hstep, ?_, hsingle, ?_⟩
  · intro m K w x hw a c hassign hc t
    have hnn : 0 ≤ quantMSE w x (a t) (c t) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
    have hdesc := (@hstep m K w x hw (a t) (a (t + 1)) (c t) (hassign t)).2.2.1
    rw [← hc t] at hdesc
    exact ⟨hnn, hdesc⟩
  · intro a b K hab hK Δ
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
    have hΔpos : 0 < Δ := div_pos (by linarith) hKpos
    have htot : ∑ k : Fin K,
        ∫ t in (a + (k.val : ℝ) * Δ)..(a + ((k.val : ℝ) + 1) * Δ),
          (t - (a + ((k.val : ℝ) + 1 / 2) * Δ)) ^ 2 = (b - a) * Δ ^ 2 / 12 := by
      have hterm : ∀ k : Fin K,
          ∫ t in (a + (k.val : ℝ) * Δ)..(a + ((k.val : ℝ) + 1) * Δ),
            (t - (a + ((k.val : ℝ) + 1 / 2) * Δ)) ^ 2 = Δ ^ 3 / 12 := by
        intro k
        have hs := (hsingle (a + (k.val : ℝ) * Δ) Δ (a + ((k.val : ℝ) + 1 / 2) * Δ) hΔpos).1
        have hend : a + (k.val : ℝ) * Δ + Δ = a + ((k.val : ℝ) + 1) * Δ := by ring
        have hmid : a + ((k.val : ℝ) + 1 / 2) * Δ = a + (k.val : ℝ) * Δ + Δ / 2 := by ring
        rw [hend, hmid] at hs
        have hz : (a + (k.val : ℝ) * Δ + Δ / 2 - (a + (k.val : ℝ) * Δ + Δ / 2)) ^ 2 = 0 := by ring
        rw [hz, mul_zero, add_zero] at hs
        rw [← hmid] at hs
        exact hs
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp [Δ]
      field_simp [hKpos.ne']
    have hba : 0 < b - a := by linarith
    refine ⟨htot, ?_, ?_⟩
    · rw [htot]; field_simp [hba.ne']
    · dsimp [Δ]; field_simp [hKpos.ne']

/-! ## Section 4: Concrete Quantitative Witnesses -/

/-- **Theorem 4 (Concrete `M41` Quantitative Witnesses)**:
    1. Binary symmetric source (`m = n = 2`, `p = (1/2, 1/2)`, Hamming distortion, ANY `β > 0`):
       exact fixed point `q* = (1/2, 1/2)`, exact `F* = -log((1 + e^{-β})/2)`, global optimality,
       strict 1-step decrease `F₁ < F₀` from `q₀ = (3/4, 1/4)`, and `F_{T-1} - F* ≤ log 2 / T`.
    2. Tight prefix-free code `[[false], [true, false], [true, true]]` on `(1/2, 1/4, 1/4)`:
       prefix-free, Kraft sum `= 1`, `H₂ = 3/2`, expected length `= 3/2`.
    3. `K = 4` uniform quantization on `[0, 1]`: normalized MSE `= 1/192`; on `[0, 1/4]`:
       single-bin normalized MSE `= 1/192`, single-bin integral `= 1/768`, and 2-bin
       normalized MSE `= 1/768`.
    4. Concrete 2-cluster Lloyd step on `[0, 2, 10, 12]` from `c₀ = [0, 4]` to `c₁ = [1, 11]`:
       MSE drops strictly from `104` to `4` with exact squared-shift drop `100`. -/
theorem blahut_kraft_lloyd_m41_witness :
    -- 1. Binary symmetric source Blahut–Arimoto for ANY β > 0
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
    -- 2. Tight prefix-free code matching Shannon entropy H₂ = 3/2
    (let c : Fin 3 → List Bool := ![[false], [true, false], [true, true]]
     let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
     IsPrefixFree c ∧
     ∑ i : Fin 3, (2 : ℝ)⁻¹ ^ (c i).length = 1 ∧
     shannonH2 p = 3 / 2 ∧
     ∑ i : Fin 3, p i * ((c i).length : ℝ) = 3 / 2) ∧
    -- 3. Uniform quantization Bennett law on [0, 1] (K = 4) and [0, 1/4]
    (((1 - 0 : ℝ)⁻¹ * ∑ k : Fin 4,
        ∫ t in ((k.val : ℝ) * (1 / 4))..(((k.val : ℝ) + 1) * (1 / 4)),
          (t - ((k.val : ℝ) + 1 / 2) * (1 / 4)) ^ 2 = 1 / 192) ∧
     (∫ t in (0 : ℝ)..(1 / 4), (t - 1 / 8) ^ 2 = 1 / 768) ∧
     ((1 / 4 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(1 / 4), (t - 1 / 8) ^ 2 = 1 / 192) ∧
     ((1 / 4 : ℝ)⁻¹ * ∑ k : Fin 2,
        ∫ t in ((k.val : ℝ) * (1 / 8))..(((k.val : ℝ) + 1) * (1 / 8)),
          (t - ((k.val : ℝ) + 1 / 2) * (1 / 8)) ^ 2 = 1 / 768)) ∧
    -- 4. Concrete 2-cluster Lloyd step: MSE 104 → 4 (exact shift drop 100)
    (let w : Fin 4 → ℝ := ![1, 1, 1, 1]
     let x : Fin 4 → ℝ := ![0, 2, 10, 12]
     let a₀ : Fin 4 → Fin 2 := ![0, 0, 0, 0]
     let a₁ : Fin 4 → Fin 2 := ![0, 0, 1, 1]
     let c₀ : Fin 2 → ℝ := ![0, 4]
     let c₁ := clusterCentroid w x a₁ c₀
     c₁ 0 = 1 ∧ c₁ 1 = 11 ∧
     quantMSE w x a₁ c₀ = 104 ∧ quantMSE w x a₁ c₁ = 4 ∧
     quantMSE w x a₁ c₁ < quantMSE w x a₀ c₀) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- 1. Binary symmetric source
  · intro β hβ p d qStar QStar fStar q₀ qSeq FSeq
    set a : ℝ := Real.exp (-β) with ha_def
    have ha_pos : 0 < a := Real.exp_pos _
    have ha_lt1 : a < 1 := by
      have := Real.exp_lt_one_iff.mpr (by linarith : -β < 0)
      exact this
    have hp : IsSimplex p := ⟨fun i => by fin_cases i <;> norm_num [p], by simp [Fin.sum_univ_two, p]; norm_num⟩
    have hqS : IsPosSimplex qStar :=
      ⟨fun i => by fin_cases i <;> norm_num [qStar], by simp [Fin.sum_univ_two, qStar]; norm_num⟩
    have hq₀ : IsPosSimplex q₀ :=
      ⟨fun i => by fin_cases i <;> norm_num [q₀], by simp [Fin.sum_univ_two, q₀]; norm_num⟩
    have hQS_eq : QStar = baQStep d β qStar := by
      funext x y
      unfold QStar baQStep baZ
      rw [Fin.sum_univ_two]
      fin_cases x <;> fin_cases y <;>
        simp [d, qStar, ← ha_def] <;> field_simp [(by linarith : 0 < 1 + a).ne'] <;> ring
    have hmarg_S : baMarg p QStar = qStar := by
      funext y
      unfold baMarg
      rw [Fin.sum_univ_two]
      fin_cases y <;> simp [p, QStar, qStar, ← ha_def] <;>
        field_simp [(by linarith : 0 < 1 + a).ne'] <;> ring
    have hfS : baFreeEnergy p d β QStar qStar = fStar := by
      rw [hQS_eq, ba_Q_step_freeEnergy_eq (by norm_num) p d β hqS.1]
      rw [Fin.sum_univ_two]
      have hZ0 : baZ d β qStar 0 = (1 + a) / 2 := by
        unfold baZ; rw [Fin.sum_univ_two]; simp [d, qStar, ← ha_def]; ring
      have hZ1 : baZ d β qStar 1 = (1 + a) / 2 := by
        unfold baZ; rw [Fin.sum_univ_two]; simp [d, qStar, ← ha_def]; ring
      rw [hZ0, hZ1]; dsimp [p, fStar]; rw [← ha_def]; ring
    have hBA_S := blahut_arimoto_alternating_min_and_convergence (by norm_num) hp d β hqS
    have hopt : ∀ Q, (∀ x, IsSimplex (Q x)) → fStar ≤ baFreeEnergy p d β Q (baMarg p Q) := by
      intro Q hQ
      have hfixed : baSeq p d β qStar 1 = qStar := by
        change baqStep p d β qStar = qStar
        unfold baqStep
        rw [← hQS_eq, hmarg_S]
      have hCT0 := hBA_S.2.2.2.2.1 Q (baMarg p Q) hQ rfl 0
      change baFreeEnergy p d β (baQStep d β qStar) (baSeq p d β qStar 1) -
        baFreeEnergy p d β Q (baMarg p Q) ≤
        klDiv (baMarg p Q) qStar - klDiv (baMarg p Q) (baSeq p d β qStar 1) at hCT0
      rw [hfixed, sub_self, ← hQS_eq, hfS] at hCT0
      linarith
    have hq1_0 : qSeq 1 0 = (3 / 2) * (1 / (3 + a) + a / (3 * a + 1)) := by
      change baqStep p d β q₀ 0 = _
      unfold baqStep baMarg baQStep baZ
      simp only [Fin.sum_univ_two, p, d, q₀, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, ↓reduceIte, neg_mul, mul_zero, neg_zero, Real.exp_zero, mul_one,
        zero_ne_one, one_ne_zero, ← ha_def]
      field_simp [(by linarith : 0 < 3 + a).ne', (by linarith : 0 < 3 * a + 1).ne']
    have hq1_lt : qSeq 1 0 < 3 / 4 := by
      rw [hq1_0]
      have hdiff : (3 / 2) * (1 / (3 + a) + a / (3 * a + 1)) - 3 / 4 =
          -3 * (1 - a) ^ 2 / (4 * (3 + a) * (3 * a + 1)) := by
        field_simp [(by linarith : 0 < 3 + a).ne', (by linarith : 0 < 3 * a + 1).ne']
        ring
      have hneg : -3 * (1 - a) ^ 2 / (4 * (3 + a) * (3 * a + 1)) < 0 :=
        div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ha_lt1.ne')])
          (by positivity)
      linarith
    have hBA := blahut_arimoto_alternating_min_and_convergence (by norm_num) hp d β hq₀
    have hdec : FSeq 1 < FSeq 0 := by
      have hm0 := (hBA.2.2.2.1 0).1
      have hQ0_ne : baQStep d β (qSeq 0) 0 ≠ baQStep d β (qSeq 1) 0 := by
        intro heq
        have h00 := congrFun heq 0
        have hq1_pos : 0 < qSeq 1 0 := (hBA.1 1).1.1 0
        have hq1_sum : qSeq 1 0 + qSeq 1 1 = 1 := by
          have := (hBA.1 1).1.2; rwa [Fin.sum_univ_two] at this
        have hq1_1 : qSeq 1 1 = 1 - qSeq 1 0 := by linarith
        unfold baQStep baZ at h00
        simp only [Fin.sum_univ_two, d, ↓reduceIte, neg_mul, mul_zero, neg_zero,
          Real.exp_zero, mul_one, zero_ne_one, ← ha_def] at h00
        have hq0_0 : qSeq 0 0 = 3 / 4 := rfl
        have hq0_1 : qSeq 0 1 = 1 / 4 := rfl
        rw [hq0_0, hq0_1, hq1_1] at h00
        have hd1 : 0 < (3 : ℝ) / 4 + 1 / 4 * a := by positivity
        have hd2 : 0 < qSeq 1 0 + (1 - qSeq 1 0) * a := by
          have h1 : 0 < (1 - qSeq 1 0) * a := mul_pos (by linarith) ha_pos
          linarith
        have hcross : (3 / 4 : ℝ) * (qSeq 1 0 + (1 - qSeq 1 0) * a) =
            qSeq 1 0 * (3 / 4 + 1 / 4 * a) := by
          have := (div_eq_div_iff hd1.ne' hd2.ne').mp h00
          linarith
        have : a * (3 / 4 - qSeq 1 0) = 0 := by linarith
        exact (mul_ne_zero ha_pos.ne' (by linarith)) this
      have hQ0_s : IsSimplex (baQStep d β (qSeq 0) 0) :=
        ⟨fun y => (((hBA.1 0).2 0).1 y).le, ((hBA.1 0).2 0).2⟩
      have hkl_pos : 0 < klDiv (baQStep d β (qSeq 0) 0) (baQStep d β (qSeq 1) 0) := by
        have hg := gibbs_kl_nonneg_and_eq_zero hQ0_s ((hBA.1 1).2 0)
        exact lt_of_le_of_ne hg.1 (fun hz => hQ0_ne (hg.2.mp hz.symm))
      have hsum_pos : 0 < ∑ x : Fin 2, p x * klDiv (baQStep d β (qSeq 0) x) (baQStep d β (qSeq 1) x) :=
        Finset.sum_pos' (fun x _ => mul_nonneg (hp.1 x)
          (gibbs_kl_nonneg_and_eq_zero
            ⟨fun y => (((hBA.1 0).2 x).1 y).le, ((hBA.1 0).2 x).2⟩ ((hBA.1 1).2 x)).1)
          ⟨0, Finset.mem_univ 0, mul_pos (by norm_num [p]) hkl_pos⟩
      have hkl2_nn : 0 ≤ klDiv (qSeq 2) (qSeq 1) :=
        (gibbs_kl_nonneg_and_eq_zero ⟨fun y => ((hBA.1 2).1.1 y).le, (hBA.1 2).1.2⟩ (hBA.1 1).1).1
      linarith
    have hrate : ∀ T : ℕ, 1 ≤ T → FSeq (T - 1) - fStar ≤ Real.log 2 / (T : ℝ) := by
      intro T hT
      have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
      have hQS_s : ∀ x, IsSimplex (QStar x) := fun x => by
        rw [hQS_eq]; exact ⟨fun y => ((baQStep_pos_simplex (by norm_num) d β hqS.1 x).1 y).le,
          (baQStep_pos_simplex (by norm_num) d β hqS.1 x).2⟩
      have hr := (hBA.2.2.2.2.2.1 QStar qStar hQS_s hmarg_S.symm T hT).1
      rw [hfS] at hr
      have hkl0 : klDiv qStar q₀ ≤ Real.log 2 := by
        unfold klDiv klTerm
        rw [Fin.sum_univ_two]
        simp only [qStar, q₀, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          show (1 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
        have h1 : (1 / 2 : ℝ) * Real.log ((1 / 2) / (3 / 4)) +
            (1 / 2 : ℝ) * Real.log ((1 / 2) / (1 / 4)) =
            (1 / 2 : ℝ) * Real.log (4 / 3) := by
          rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        rw [h1]
        have hlog43 : Real.log (4 / 3) ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
        have hlog2p : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
        linarith
      exact hr.trans (div_le_div_of_nonneg_right hkl0 hTpos.le)
    exact ⟨hfS, hopt, hq1_lt, hdec, hrate⟩
  -- 2. Tight prefix-free code
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hne
      fin_cases i <;> fin_cases j <;> simp_all [List.IsPrefix]
    · rw [Fin.sum_univ_three]; simp; norm_num
    · unfold shannonH2
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons,
        show (1 / 2 : ℝ) ≠ 0 by norm_num, show (1 / 4 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
      have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
        rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]; ring
      have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [hlog2, hlog4]
      field_simp [hl]
      norm_num
    · rw [Fin.sum_univ_three]; simp; norm_num
  -- 3. Bennett uniform quantization witnesses
  · have hb := lloyd_max_optimal_quantization
    have h4 := hb.2.2.2 0 1 4 (by norm_num) (by norm_num)
    have h4_eq : (1 - 0 : ℝ)⁻¹ * ∑ k : Fin 4,
        ∫ t in ((k.val : ℝ) * (1 / 4))..(((k.val : ℝ) + 1) * (1 / 4)),
          (t - ((k.val : ℝ) + 1 / 2) * (1 / 4)) ^ 2 = 1 / 192 := by
      convert h4.2.1 using 1
      · norm_num
      · norm_num
    have hs := hb.2.2.1 0 (1 / 4) (1 / 8) (by norm_num)
    have h1_int : ∫ t in (0 : ℝ)..(1 / 4), (t - 1 / 8) ^ 2 = 1 / 768 := by
      have := hs.1; norm_num at this; exact this
    have h1_avg : (1 / 4 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..(1 / 4), (t - 1 / 8) ^ 2 = 1 / 192 := by
      rw [h1_int]; norm_num
    have h2 := hb.2.2.2 0 (1 / 4) 2 (by norm_num) (by norm_num)
    have h2_avg : (1 / 4 : ℝ)⁻¹ * ∑ k : Fin 2,
        ∫ t in ((k.val : ℝ) * (1 / 8))..(((k.val : ℝ) + 1) * (1 / 8)),
          (t - ((k.val : ℝ) + 1 / 2) * (1 / 8)) ^ 2 = 1 / 768 := by
      convert h2.2.1 using 1
      · norm_num
      · norm_num
    exact ⟨h4_eq, h1_int, h1_avg, h2_avg⟩
  -- 4. Concrete 2-cluster Lloyd step witness
  · intro w x a₀ a₁ c₀ c₁
    have hW0 : clusterWt w a₁ 0 = 2 := by
      unfold clusterWt
      rw [show (Finset.univ.filter fun i : Fin 4 => a₁ i = 0) = {0, 1} by decide]
      norm_num [w]
    have hW1 : clusterWt w a₁ 1 = 2 := by
      unfold clusterWt
      rw [show (Finset.univ.filter fun i : Fin 4 => a₁ i = 1) = {2, 3} by decide]
      simp [w]; norm_num
    have hc1_0 : c₁ 0 = 1 := by
      unfold c₁ clusterCentroid
      rw [hW0]
      simp only [show (0 : ℝ) < 2 by norm_num, ↓reduceIte]
      rw [show (Finset.univ.filter fun i : Fin 4 => a₁ i = 0) = {0, 1} by decide]
      norm_num [w, x]
    have hc1_1 : c₁ 1 = 11 := by
      unfold c₁ clusterCentroid
      rw [hW1]
      simp only [show (0 : ℝ) < 2 by norm_num, ↓reduceIte]
      rw [show (Finset.univ.filter fun i : Fin 4 => a₁ i = 1) = {2, 3} by decide]
      simp [w, x]; norm_num
    have hmse_10 : quantMSE w x a₁ c₀ = 104 := by
      unfold quantMSE; rw [Fin.sum_univ_four]; simp [w, x, a₁, c₀]; norm_num
    have hmse_11 : quantMSE w x a₁ c₁ = 4 := by
      unfold quantMSE; rw [Fin.sum_univ_four]
      simp [w, x, a₁, hc1_0, hc1_1]; norm_num
    have hmse_00 : quantMSE w x a₀ c₀ = 248 := by
      unfold quantMSE; rw [Fin.sum_univ_four]; simp [w, x, a₀, c₀]; norm_num
    exact ⟨hc1_0, hc1_1, hmse_10, hmse_11, by linarith⟩

end TheoryLab.NNSubRiemannian.M41
