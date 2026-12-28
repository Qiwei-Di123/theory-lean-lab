import Mathlib

/-!
# D51 (`D-16` | NEW Level-2 Frontier: Branching Processes & Percolation Threshold, Queueing Theory, Eigen Error Threshold & Braess's Paradox)

Opens brand-new Level-2 frontier **`D-16`** (**233rd Lean file**), establishing four foundational
dynamical phase-transition and equilibrium laws across probability, networks, evolution, and
routing games:

1. **Galton–Watson Extinction Phase Transition & Poisson / Erdős–Rényi Threshold
   (`galton_watson_extinction_phase_transition`)**:
   - Exact finite-support probability generating function `pgf p s = ∑ k, p k * s ^ k` on `[0, 1]`,
     its exact first and second derivatives (`HasDerivAt`), monotonicity, and strict convexity
     whenever `∃ k ≥ 2, 0 < p k`.
   - Sharp extinction threshold for `q_t = pgf p ^ [t] 0`:
     - If `m < 1` OR (`m = 1 ∧ p 1 < 1`), then `s < pgf p s` on `[0, 1)`, `1` is the unique fixed
       point in `[0, 1]`, and `q_t → 1` (almost-sure extinction).
     - **Sharp Role-2 exception caught**: deterministic single-child `p 1 = 1` has `m = 1` yet
       `pgf p s = s`, so `q_t = 0 → 0 ≠ 1` (`gw_p1_eq_one_exception`)!
     - If `m > 1`, then `pgf p` has a unique fixed point `q* ∈ [0, 1)` (the least fixed point in
       `[0, 1]`, with `q* = 0 ↔ p 0 = 0`), and `q_t → q* < 1` (positive survival probability!).
   - Exact Erdős–Rényi / Poisson-limit PGF `poisPgf c s = exp (c * (s - 1))` (with pointwise
     Binomial limit `(1 + c * (s - 1) / n)^n → poisPgf c s`): sharp threshold at `c = 1`
     (`0 < c ≤ 1 ⇒ q* = 1` vs. `c > 1 ⇒ ∃! q* ∈ (0, 1)` with `q_t → q*`).

2. **Queueing Theory: `M/M/1`, `M/M/c` Erlang-C, Little's Law & Burke's Reversibility
   (`queueing_mm1_mmc_and_little_law`)**:
   - `M/M/1` (`λ, μ > 0, ρ = λ / μ`): exact detailed balance `π_n λ = π_{n+1} μ`, normalizability
     iff `ρ < 1` (non-existence of any normalized stationary distribution for `ρ ≥ 1`), exact mean
     `L = ρ / (1 - ρ)`, exact variance `Var = ρ / (1 - ρ)²`, mean wait `W = 1 / (μ - λ)`,
     `L_q = ρ² / (1 - ρ)`, `W_q = ρ / (μ - λ)`, and exact Little's Law `L = λ W, L_q = λ W_q`.
   - **Sample-path Little's Law** (`sample_path_little_law`): for ANY finite job set `J` arriving
     and departing in `[0, T]` (`T > 0`), exact `intervalIntegral` identity
     `L̄_T = (1/T) ∫_0^T N(t) dt = (|J|/T) * ((1/|J|) ∑ (d_i - a_i)) = λ̄_T * W̄_T`!
   - `M/M/c` Erlang-C (`c ≥ 1, a = λ / μ, ρ = λ / (c μ)`): exact birth–death detailed balance,
     normalization `HasSum (mmcWeight c a) (mmcZ c a)` iff `ρ < 1` (non-existence for `ρ ≥ 1`),
     exact Erlang-C delay probability, `L_q = C(c, a) ρ / (1 - ρ)`, `L = L_q + a`, Little's Law,
     output-flux balance `= λ` (Burke's mean departure law), and exact CTMC finite-path
     **time-reversibility** (Kelly's formulation of Burke's theorem)!

3. **Eigen's Replicator–Mutator Quasispecies Error Threshold
   (`eigen_replicator_mutator_error_threshold`)**:
   - Two-class Eigen quasispecies ODE `x' = x ((Q σ - 1) - (σ - 1) x)` (`σ > 1, 0 < μ < 1,
     Q = (1 - μ)^L`): exact 3-regime Bernoulli phase transition at **`Q σ = 1`**:
     - `Q σ < 1` (error catastrophe): exponential collapse `x(t) ≤ x(0) e^{(Q σ - 1) t} → 0`.
     - `Q σ = 1` (critical): exact `x(t) = x(0) / (1 + (σ - 1) x(0) t)` (`Θ(1/t)` slowing down).
     - `Q σ > 1` (survival): exact `x(t) = x* / (1 + (x*/x(0) - 1) e^{-(Q σ - 1) t}) → x*`
       where `x* = (Q σ - 1) / (σ - 1) ∈ (0, 1]`, plus linearization eigenvalues `±(Q σ - 1)`.
   - Exact maximum maintainable genome length `L_max = log σ / (-log (1 - μ))`:
     `Q σ > 1 ↔ (L : ℝ) < L_max`, plus classic small-`μ` upper bound `L_max ≤ log σ / μ`.
   - Linearized `2×2` Eigen matrix `M = [[Q σ, 0], [(1 - Q) σ, 1]]`: exact characteristic
     polynomial, dominant eigenvalue `max (Q σ) 1`, and eigenvector crossing at `Q σ = 1`!

4. **Parameterized Braess's Paradox & Concrete Witnesses
   (`braess_paradox_and_d51_witness`)**:
   - 4-node Braess network with parameterized shortcut cost `c ≥ 0` (`S→A: f`, `A→T: 1`, `S→B: 1`,
     `B→T: f`, `A→B: c`):
     - Before shortcut: unique Wardrop equilibrium `(1/2, 1/2)` with latency `3/2` = unique social
       optimum.
     - With shortcut `c ≥ 0`: exact phase transition at **`c_crit = 1/2`**:
       - `0 ≤ c < 1/2`: unique Wardrop equilibrium `(c, c, 1 - 2c)` with latency `2 - c > 3/2`,
         exact Price of Anarchy `2(2 - c)/3 ∈ (1, 4/3]` (`4/3` at `c = 0`!).
       - `c ≥ 1/2`: unique Wardrop equilibrium `(1/2, 1/2, 0)` with latency `3/2` (`PoA = 1`).
     - Social optimum is ALWAYS uniquely `(1/2, 1/2, 0)` with total latency `3/2` via the exact
       algebraic gap `T(x, y, z) - 3/2 = ½ (x - y)² + ½ z² + c z`.
   - Concrete witnesses: binary Galton–Watson `p = ![1/4, 0, 3/4]` (`m = 3/2, q* = 1/3`), cubic
     `p = ![1/3, 0, 0, 2/3]` (`m = 2, q* = (√3 - 1)/2`), critical `p = ![1/2, 0, 1/2]` (`q* = 1`),
     degenerate `p = ![0, 1, 0]` (`q* = 0`), Poisson `c = 1/2` vs `c = 2`, `M/M/1` (`ρ = 1/2`),
     `M/M/2` (`λ = μ = 2`), Eigen (`σ = 4, μ = 1/2, L_max = 2`), and Braess (`c = 0, 1/4, 1/2`).
-/

namespace TheoryLab.NNSubRiemannian.D51

open scoped BigOperators
open Filter Topology

/-! ## Section 1: Galton–Watson Branching Process & Erdős–Rényi / Poisson Threshold -/

/-- Valid finite-support probability distribution on `{0, 1, ..., K}`. -/
def IsOffspringPMF {K : ℕ} (p : Fin (K + 1) → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ ∑ k : Fin (K + 1), p k = 1

/-- Probability generating function `G(s) = ∑_{k=0}^K p_k s^k`. -/
def pgf {K : ℕ} (p : Fin (K + 1) → ℝ) (s : ℝ) : ℝ :=
  ∑ k : Fin (K + 1), p k * s ^ (k : ℕ)

/-- Formal first derivative `G'(s) = ∑_{k=0}^K k p_k s^{k-1}` (safe at `s = 0`). -/
def pgfDeriv {K : ℕ} (p : Fin (K + 1) → ℝ) (s : ℝ) : ℝ :=
  ∑ k : Fin (K + 1), (k : ℝ) * p k * s ^ ((k : ℕ) - 1)

/-- Formal second derivative `G''(s) = ∑_{k=0}^K k(k-1) p_k s^{k-2}` (safe at `s = 0`). -/
def pgfDeriv2 {K : ℕ} (p : Fin (K + 1) → ℝ) (s : ℝ) : ℝ :=
  ∑ k : Fin (K + 1), (k : ℝ) * ((k : ℝ) - 1) * p k * s ^ ((k : ℕ) - 2)

/-- Mean offspring number `m = ∑ k p_k = G'(1)`. -/
def gwMean {K : ℕ} (p : Fin (K + 1) → ℝ) : ℝ :=
  ∑ k : Fin (K + 1), (k : ℝ) * p k

/-- Extinction probability after `t` generations: `q_0 = 0`, `q_{t+1} = G(q_t)`. -/
def gwIter {K : ℕ} (p : Fin (K + 1) → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => pgf p (gwIter p t)

/-- Poisson / Erdős–Rényi offspring generating function `G_c(s) = exp(c (s - 1))`. -/
noncomputable def poisPgf (c s : ℝ) : ℝ :=
  Real.exp (c * (s - 1))

/-- Poisson extinction iteration `q_0 = 0`, `q_{t+1} = exp(c (q_t - 1))`. -/
noncomputable def poisIter (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => poisPgf c (poisIter c t)

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ)
    (x : ℝ) (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (hasDerivAt_const x (0 : ℝ))
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hadd := h1.add h2
    have hfeq : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y; exact Finset.sum_insert ha
    rw [hfeq, Finset.sum_insert ha]
    exact hadd

private lemma hasDerivAt_pow_term (c : ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (fun x => c * x ^ k) ((k : ℝ) * c * s ^ (k - 1)) s := by
  cases k with
  | zero =>
    simpa using (hasDerivAt_const s c)
  | succ m =>
    have h := (hasDerivAt_pow (m + 1) s).const_mul c
    convert h using 1
    push_cast
    ring

private lemma hasDerivAt_deriv_term (c : ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (fun x => (k : ℝ) * c * x ^ (k - 1))
      ((k : ℝ) * ((k : ℝ) - 1) * c * s ^ (k - 2)) s := by
  cases k with
  | zero =>
    simpa using (hasDerivAt_const s (0 : ℝ))
  | succ m =>
    cases m with
    | zero =>
      have h : HasDerivAt (fun _ : ℝ => c) 0 s := hasDerivAt_const s c
      simpa using h
    | succ r =>
      have h := (hasDerivAt_pow (r + 1) s).const_mul (((r + 2 : ℕ) : ℝ) * c)
      convert h using 1
      have : r + 2 - 2 = r := by omega
      rw [this]
      push_cast
      ring

/-- Exact first derivative of the probability generating function. -/
lemma hasDerivAt_pgf {K : ℕ} (p : Fin (K + 1) → ℝ) (s : ℝ) :
    HasDerivAt (pgf p) (pgfDeriv p s) s := by
  unfold pgf pgfDeriv
  exact hasDerivAt_finset_sum Finset.univ _ _ s (fun k _ => hasDerivAt_pow_term (p k) k.val s)

/-- Exact second derivative of the probability generating function. -/
lemma hasDerivAt_pgfDeriv {K : ℕ} (p : Fin (K + 1) → ℝ) (s : ℝ) :
    HasDerivAt (pgfDeriv p) (pgfDeriv2 p s) s := by
  unfold pgfDeriv pgfDeriv2
  exact hasDerivAt_finset_sum Finset.univ _ _ s (fun k _ => hasDerivAt_deriv_term (p k) k.val s)

lemma pgf_continuous {K : ℕ} (p : Fin (K + 1) → ℝ) : Continuous (pgf p) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_pgf p s).continuousAt

lemma pgfDeriv_continuous {K : ℕ} (p : Fin (K + 1) → ℝ) : Continuous (pgfDeriv p) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_pgfDeriv p s).continuousAt

lemma pgf_one {K : ℕ} {p : Fin (K + 1) → ℝ} (hp : IsOffspringPMF p) : pgf p 1 = 1 := by
  unfold pgf
  simp [hp.2]

lemma pgf_zero {K : ℕ} (p : Fin (K + 1) → ℝ) : pgf p 0 = p ⟨0, Nat.succ_pos K⟩ := by
  unfold pgf
  rw [Finset.sum_eq_single ⟨0, Nat.succ_pos K⟩]
  · simp
  · intro k _ hk
    have hne : (k : ℕ) ≠ 0 := by intro h0; apply hk; exact Fin.ext h0
    simp [zero_pow hne]
  · simp

lemma pgfDeriv_one {K : ℕ} (p : Fin (K + 1) → ℝ) : pgfDeriv p 1 = gwMean p := by
  unfold pgfDeriv gwMean; simp

lemma pgf_nonneg {K : ℕ} {p : Fin (K + 1) → ℝ} (hp : IsOffspringPMF p) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ pgf p s :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hp.1 k) (pow_nonneg hs _)

lemma pgf_mono {K : ℕ} {p : Fin (K + 1) → ℝ} (hp : IsOffspringPMF p)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : pgf p s ≤ pgf p t :=
  Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst _) (hp.1 k)

lemma pgfDeriv_nonneg {K : ℕ} {p : Fin (K + 1) → ℝ} (hp : IsOffspringPMF p) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ pgfDeriv p s :=
  Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp.1 k)) (pow_nonneg hs _)

lemma pgfDeriv_mono {K : ℕ} {p : Fin (K + 1) → ℝ} (hp : IsOffspringPMF p)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : pgfDeriv p s ≤ pgfDeriv p t :=
  Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst _)
      (mul_nonneg (Nat.cast_nonneg _) (hp.1 k))

lemma pgfDeriv2_nonneg {K : ℕ} {p : Fin (K + 1) → ℝ} (hp : IsOffspringPMF p) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ pgfDeriv2 p s := by
  refine Finset.sum_nonneg fun k _ => ?_
  have hkk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
    by_cases hk : (k : ℕ) = 0
    · simp [hk]
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      nlinarith
  exact mul_nonneg (mul_nonneg hkk (hp.1 k)) (pow_nonneg hs _)

lemma pgfDeriv2_pos {K : ℕ} {p : Fin (K + 1) → ℝ} (hp : IsOffspringPMF p)
    (h2 : ∃ k : Fin (K + 1), 2 ≤ (k : ℕ) ∧ 0 < p k) {s : ℝ} (hs : 0 < s) :
    0 < pgfDeriv2 p s := by
  obtain ⟨k0, hk0, hpk0⟩ := h2
  refine Finset.sum_pos' (fun k _ => ?_) ⟨k0, Finset.mem_univ k0, ?_⟩
  · have hkk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      by_cases hk : (k : ℕ) = 0
      · simp [hk]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
        nlinarith
    exact mul_nonneg (mul_nonneg hkk (hp.1 k)) (pow_nonneg hs.le _)
  · have hkr : (2 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hk0
    have hkk : 0 < (k0 : ℝ) * ((k0 : ℝ) - 1) := by nlinarith
    exact mul_pos (mul_pos hkk hpk0) (pow_pos hs _)

/-- Strict monotonicity of `G'` on `[0, ∞)` whenever `P(X ≥ 2) > 0`. -/
lemma pgfDeriv_strictMonoOn {K : ℕ} {p : Fin (K + 1) → ℝ} (hp : IsOffspringPMF p)
    (h2 : ∃ k : Fin (K + 1), 2 ≤ (k : ℕ) ∧ 0 < p k) :
    StrictMonoOn (pgfDeriv p) (Set.Ici 0) := by
  intro a ha b _ hab
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (pgfDeriv p) (pgfDeriv2 p) hab
    (pgfDeriv_continuous p).continuousOn (fun x _ => hasDerivAt_pgfDeriv p x)
  have hcpos : 0 < c := lt_of_le_of_lt ha hc.1
  have hpos := pgfDeriv2_pos hp h2 hcpos
  rw [hslope] at hpos
  have hba : 0 < b - a := sub_pos.mpr hab
  have hnum : 0 < pgfDeriv p b - pgfDeriv p a := by
    exact (div_pos_iff_of_pos_right hba).mp hpos
  linarith

/-- Strict convexity of `G` on `[0, ∞)` from strict monotonicity of `G'`. -/
private lemma strictConvexOn_of_hasDerivAt_strictMono {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hmono : StrictMonoOn f' (Set.Ici a)) :
    StrictConvexOn ℝ (Set.Icc a b) f := by
  refine ⟨convex_Icc a b, ?_⟩
  intro x hx y hy hxy u v hu hv huv
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun s => (hderiv s).continuousAt
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · set z := u * x + v * y
    have hyx : 0 < y - x := sub_pos.mpr hlt
    have hzx : z - x = v * (y - x) := by dsimp [z]; linear_combination x * huv
    have hyz : y - z = u * (y - x) := by dsimp [z]; linear_combination -y * huv
    have hxz : x < z := by linarith [mul_pos hv hyx]
    have hzy : z < y := by linarith [mul_pos hu hyx]
    obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope f f' hxz hcont.continuousOn
      (fun t _ => hderiv t)
    obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope f f' hzy hcont.continuousOn
      (fun t _ => hderiv t)
    have hc1_mem : c1 ∈ Set.Ici a := le_trans hx.1 hc1.1.le
    have hc2_mem : c2 ∈ Set.Ici a := le_trans hc1_mem (le_trans hc1.2.le hc2.1.le)
    have hlt' : f' c1 < f' c2 := hmono hc1_mem hc2_mem (lt_trans hc1.2 hc2.1)
    rw [hs1, hs2] at hlt'
    have h1 : 0 < z - x := sub_pos.mpr hxz
    have h2 : 0 < y - z := sub_pos.mpr hzy
    have hmul : (f z - f x) * (y - z) < (f y - f z) * (z - x) :=
      (div_lt_div_iff₀ h1 h2).mp hlt'
    rw [hzx, hyz] at hmul
    have hcore : (f z - f x) * u < (f y - f z) * v := by
      have : ((f z - f x) * u) * (y - x) < ((f y - f z) * v) * (y - x) := by linarith
      exact lt_of_mul_lt_mul_right this hyx.le
    simp only [smul_eq_mul]
    have : f z = (u + v) * f z := by rw [huv, one_mul]
    linarith
  · set z := u * x + v * y
    have hxy' : 0 < x - y := sub_pos.mpr hgt
    have hzy' : z - y = u * (x - y) := by dsimp [z]; linear_combination y * huv
    have hxz' : x - z = v * (x - y) := by dsimp [z]; linear_combination -x * huv
    have hyz : y < z := by linarith [mul_pos hu hxy']
    have hzx : z < x := by linarith [mul_pos hv hxy']
    obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope f f' hyz hcont.continuousOn
      (fun t _ => hderiv t)
    obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope f f' hzx hcont.continuousOn
      (fun t _ => hderiv t)
    have hc1_mem : c1 ∈ Set.Ici a := le_trans hy.1 hc1.1.le
    have hc2_mem : c2 ∈ Set.Ici a := le_trans hc1_mem (le_trans hc1.2.le hc2.1.le)
    have hlt' : f' c1 < f' c2 := hmono hc1_mem hc2_mem (lt_trans hc1.2 hc2.1)
    rw [hs1, hs2] at hlt'
    have h1 : 0 < z - y := sub_pos.mpr hyz
    have h2 : 0 < x - z := sub_pos.mpr hzx
    have hmul : (f z - f y) * (x - z) < (f x - f z) * (z - y) :=
      (div_lt_div_iff₀ h1 h2).mp hlt'
    rw [hzy', hxz'] at hmul
    have hcore : (f z - f y) * v < (f x - f z) * u := by
      have : ((f z - f y) * v) * (x - y) < ((f x - f z) * u) * (x - y) := by linarith
      exact lt_of_mul_lt_mul_right this hxy'.le
    simp only [smul_eq_mul]
    have : f z = (u + v) * f z := by rw [huv, one_mul]
    linarith

lemma strictConvexOn_pgf {K : ℕ} {p : Fin (K + 1) → ℝ} (hp : IsOffspringPMF p)
    (h2 : ∃ k : Fin (K + 1), 2 ≤ (k : ℕ) ∧ 0 < p k) :
    StrictConvexOn ℝ (Set.Icc 0 1) (pgf p) :=
  strictConvexOn_of_hasDerivAt_strictMono (hasDerivAt_pgf p) (pgfDeriv_strictMonoOn hp h2)

lemma gwIter_mem_Icc {K : ℕ} {p : Fin (K + 1) → ℝ} (hp : IsOffspringPMF p) (t : ℕ) :
    gwIter p t ∈ Set.Icc 0 1 := by
  induction t with
  | zero => simp [gwIter]
  | succ t ih =>
    refine ⟨pgf_nonneg hp ih.1, ?_⟩
    calc pgf p (gwIter p t) ≤ pgf p 1 := pgf_mono hp ih.1 ih.2
      _ = 1 := pgf_one hp

lemma gwIter_mono {K : ℕ} {p : Fin (K + 1) → ℝ} (hp : IsOffspringPMF p) :
    Monotone (gwIter p) := by
  refine monotone_nat_of_le_succ fun t => ?_
  induction t with
  | zero => exact pgf_nonneg hp (le_refl 0)
  | succ t ih => exact pgf_mono hp (gwIter_mem_Icc hp t).1 ih

lemma gwIter_le_fixedPoint {K : ℕ} {p : Fin (K + 1) → ℝ} (hp : IsOffspringPMF p)
    {r : ℝ} (hr0 : 0 ≤ r) (hfix : pgf p r = r) (t : ℕ) : gwIter p t ≤ r := by
  induction t with
  | zero => exact hr0
  | succ t ih =>
    calc pgf p (gwIter p t) ≤ pgf p r := pgf_mono hp (gwIter_mem_Icc hp t).1 ih
      _ = r := hfix

lemma gwIter_tendsto_fixedPoint {K : ℕ} {p : Fin (K + 1) → ℝ} (hp : IsOffspringPMF p) :
    ∃ q ∈ Set.Icc 0 1,
      pgf p q = q ∧
      (∀ r ∈ Set.Icc 0 1, pgf p r = r → q ≤ r) ∧
      Tendsto (gwIter p) atTop (nhds q) := by
  have hbdd : BddAbove (Set.range (gwIter p)) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact (gwIter_mem_Icc hp t).2⟩
  set q := ⨆ t : ℕ, gwIter p t
  have hlim : Tendsto (gwIter p) atTop (nhds q) := tendsto_atTop_ciSup (gwIter_mono hp) hbdd
  have hq0 : 0 ≤ q := le_trans (gwIter_mem_Icc hp 0).1 (le_ciSup hbdd 0)
  have hq1 : q ≤ 1 := ciSup_le fun t => (gwIter_mem_Icc hp t).2
  have hlim_shift : Tendsto (fun t => gwIter p (t + 1)) atTop (nhds q) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hlim_pgf : Tendsto (fun t => pgf p (gwIter p t)) atTop (nhds (pgf p q)) :=
    (pgf_continuous p).continuousAt.tendsto.comp hlim
  have hfix : pgf p q = q := tendsto_nhds_unique hlim_pgf hlim_shift
  have hleast : ∀ r ∈ Set.Icc 0 1, pgf p r = r → q ≤ r := fun r hr hrf =>
    ciSup_le fun t => gwIter_le_fixedPoint hp hr.1 hrf t
  exact ⟨q, ⟨hq0, hq1⟩, hfix, hleast, hlim⟩

/-- Helper: if `m > 1`, then `P(X ≥ 2) > 0`. -/
private lemma exists_ge_two_of_gwMean_gt_one {K : ℕ} {p : Fin (K + 1) → ℝ}
    (hp : IsOffspringPMF p) (hm : 1 < gwMean p) :
    ∃ k : Fin (K + 1), 2 ≤ (k : ℕ) ∧ 0 < p k := by
  by_contra hno
  push_neg at hno
  have hle : gwMean p ≤ ∑ k : Fin (K + 1), p k := by
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : (k : ℕ) < 2
    · have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast (Nat.lt_succ_iff.mp hk)
      nlinarith [hp.1 k]
    · have h2 : 2 ≤ (k : ℕ) := Nat.le_of_not_lt hk
      have h0 : p k = 0 := le_antisymm (hno k h2) (hp.1 k)
      simp [h0]
  rw [hp.2] at hle
  linarith

/-- Helper: if `m = 1` and `∀ k ≠ 1, p k = 0` fails, then `P(X ≥ 2) > 0`. -/
private lemma exists_ge_two_of_gwMean_eq_one_nondeg {K : ℕ} {p : Fin (K + 1) → ℝ}
    (hp : IsOffspringPMF p) (hm : gwMean p = 1)
    (hnondeg : ∃ k : Fin (K + 1), (k : ℕ) ≠ 1 ∧ 0 < p k) :
    ∃ k : Fin (K + 1), 2 ≤ (k : ℕ) ∧ 0 < p k := by
  by_contra hno
  push_neg at hno
  have hdiff : ∑ k : Fin (K + 1), (1 - (k : ℝ)) * p k = 0 := by
    have : ∑ k : Fin (K + 1), (1 - (k : ℝ)) * p k =
        (∑ k : Fin (K + 1), p k) - gwMean p := by
      unfold gwMean
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, hp.2, hm, sub_self]
  have hterm_nn : ∀ k ∈ (Finset.univ : Finset (Fin (K + 1))), 0 ≤ (1 - (k : ℝ)) * p k := by
    intro k _
    by_cases hk : (k : ℕ) < 2
    · have : (k : ℝ) ≤ 1 := by exact_mod_cast (Nat.lt_succ_iff.mp hk)
      nlinarith [hp.1 k]
    · have h0 : p k = 0 := le_antisymm (hno k (Nat.le_of_not_lt hk)) (hp.1 k)
      simp [h0]
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff
  obtain ⟨k0, hk0ne, hpk0⟩ := hnondeg
  have hz := hall_zero k0 (Finset.mem_univ k0)
  by_cases hk0lt : (k0 : ℕ) < 2
  · have hk0zero : (k0 : ℕ) = 0 := by omega
    simp [hk0zero] at hz
    linarith
  · exact absurd (le_antisymm (hno k0 (Nat.le_of_not_lt hk0lt)) (hp.1 k0)) hpk0.ne'

/-- Helper: existence of a root in `(0, 1)` for a strictly convex function with `g 0 ≥ 0`,
`g 1 = 0`, `g' 1 > 0`. -/
private lemma exists_unique_root_Ico_of_strictConvex {g g' : ℝ → ℝ}
    (hderiv : ∀ s, HasDerivAt g (g' s) s)
    (hg0 : 0 ≤ g 0) (hg1 : g 1 = 0) (hg'1 : 0 < g' 1)
    (hconv : StrictConvexOn ℝ (Set.Icc 0 1) g) :
    ∃! q : ℝ, q ∈ Set.Ico 0 1 ∧ g q = 0 := by
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun s => (hderiv s).continuousAt
  have hneg : ∃ x ∈ Set.Ioo (0 : ℝ) 1, g x < 0 := by
    have htend : Tendsto (fun x => (g x - g 1) / (x - 1)) (nhdsWithin 1 (Set.Iio 1)) (nhds (g' 1)) :=
      ((hasDerivAt_iff_tendsto_slope.mp (hderiv 1)).mono_left
        (nhdsWithin_mono 1 fun x hx => ne_of_lt hx)).congr (fun x => by simp [slope_def_field])
    have hev : ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Iio 1), 0 < (g x - g 1) / (x - 1) :=
      htend.eventually (lt_mem_nhds hg'1)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    set x := max (1 / 2 : ℝ) (1 - δ / 2)
    have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hx1 : x < 1 := max_lt (by norm_num) (by linarith)
    have hdist : dist x 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx1)]
      have : 1 - δ / 2 ≤ x := le_max_right _ _
      linarith
    have hpos := hball hdist hx1
    rw [hg1, sub_zero] at hpos
    have hdenom : x - 1 < 0 := sub_neg.mpr hx1
    have hgx : g x < 0 := by
      by_contra hnn
      push_neg at hnn
      have := div_nonpos_of_nonneg_of_nonpos hnn hdenom.le
      linarith
    exact ⟨x, ⟨hx0, hx1⟩, hgx⟩
  obtain ⟨x, hx, hgx⟩ := hneg
  have hmem : (0 : ℝ) ∈ Set.Icc (g x) (g 0) := ⟨hgx.le, hg0⟩
  obtain ⟨q, hqIcc, hq0⟩ := intermediate_value_Icc' hx.1.le hcont.continuousOn hmem
  have hqIco : q ∈ Set.Ico 0 1 := ⟨hqIcc.1, lt_of_le_of_lt hqIcc.2 hx.2⟩
  refine ⟨q, ⟨hqIco, hq0⟩, fun r ⟨hrIco, hr0⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hqIco.1, hqIco.2.le⟩
    have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hrIco.1, hrIco.2.le⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_refl 1⟩
    set u := (1 - q) / (1 - r)
    set v := (q - r) / (1 - r)
    have hden : 0 < 1 - r := sub_pos.mpr hrIco.2
    have hu : 0 < u := div_pos (sub_pos.mpr hqIco.2) hden
    have hv : 0 < v := div_pos (sub_pos.mpr hlt) hden
    have huv : u + v = 1 := by simp [u, v]; field_simp; ring
    have hcomb : u • r + v • (1 : ℝ) = q := by
      simp only [smul_eq_mul, u, v]; field_simp; ring
    have hlt_cv := hconv.2 hr_mem h1_mem (ne_of_lt hrIco.2) hu hv huv
    rw [hcomb] at hlt_cv
    simp only [smul_eq_mul, hr0, hg1, mul_zero, add_zero, hq0] at hlt_cv
    exact lt_irrefl 0 hlt_cv
  · have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hqIco.1, hqIco.2.le⟩
    have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hrIco.1, hrIco.2.le⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_refl 1⟩
    set u := (1 - r) / (1 - q)
    set v := (r - q) / (1 - q)
    have hden : 0 < 1 - q := sub_pos.mpr hqIco.2
    have hu : 0 < u := div_pos (sub_pos.mpr hrIco.2) hden
    have hv : 0 < v := div_pos (sub_pos.mpr hgt) hden
    have huv : u + v = 1 := by simp [u, v]; field_simp; ring
    have hcomb : u • q + v • (1 : ℝ) = r := by
      simp only [smul_eq_mul, u, v]; field_simp; ring
    have hlt_cv := hconv.2 hq_mem h1_mem (ne_of_lt hqIco.2) hu hv huv
    rw [hcomb] at hlt_cv
    simp only [smul_eq_mul, hq0, hg1, mul_zero, add_zero, hr0] at hlt_cv
    exact lt_irrefl 0 hlt_cv

/-- **Theorem 1 (Galton–Watson Extinction Phase Transition & Poisson / Erdős–Rényi Threshold)**:
Establishes strict convexity of `pgf p`, the sharp `m = 1` extinction phase transition (explicitly
isolating the degenerate `p 1 = 1` case), least fixed-point convergence `q_t → q*`, and the exact
Poisson / Erdős–Rényi threshold `q* = exp(c(q* - 1))` at `c = 1`. -/
theorem galton_watson_extinction_phase_transition :
    (∀ {K : ℕ} (p : Fin (K + 1) → ℝ), IsOffspringPMF p →
      (∃ k : Fin (K + 1), 2 ≤ (k : ℕ) ∧ 0 < p k) →
      StrictConvexOn ℝ (Set.Icc 0 1) (pgf p)) ∧
    (∀ {K : ℕ} (p : Fin (K + 1) → ℝ), IsOffspringPMF p →
      (gwMean p < 1 ∨ (gwMean p = 1 ∧ ∃ k : Fin (K + 1), (k : ℕ) ≠ 1 ∧ 0 < p k)) →
      (∀ s ∈ Set.Ico 0 1, s < pgf p s) ∧
      (∀ r ∈ Set.Icc 0 1, pgf p r = r ↔ r = 1) ∧
      Tendsto (gwIter p) atTop (nhds 1)) ∧
    (∀ {K : ℕ} (p : Fin (K + 1) → ℝ), IsOffspringPMF p →
      1 < gwMean p →
      ∃! q : ℝ, q ∈ Set.Ico 0 1 ∧ pgf p q = q ∧
        (q = 0 ↔ p ⟨0, Nat.succ_pos K⟩ = 0) ∧
        (∀ r ∈ Set.Icc 0 1, pgf p r = r → q ≤ r) ∧
        Tendsto (gwIter p) atTop (nhds q)) ∧
    (∀ (c : ℝ), 0 < c → c ≤ 1 →
      (∀ s ∈ Set.Ico 0 1, s < poisPgf c s) ∧
      (∀ r ∈ Set.Icc 0 1, poisPgf c r = r ↔ r = 1) ∧
      Tendsto (poisIter c) atTop (nhds 1)) ∧
    (∀ (c : ℝ), 1 < c →
      ∃! q : ℝ, q ∈ Set.Ioo 0 1 ∧ poisPgf c q = q ∧
        (∀ r ∈ Set.Icc 0 1, poisPgf c r = r → q ≤ r) ∧
        Tendsto (poisIter c) atTop (nhds q)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K p hp h2
    exact strictConvexOn_pgf hp h2
  · intro K p hp hsub
    have hgt : ∀ s ∈ Set.Ico 0 1, s < pgf p s := by
      intro s hs
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (pgf p) (pgfDeriv p) hs.2
        (pgf_continuous p).continuousOn (fun x _ => hasDerivAt_pgf p x)
      have hc0 : 0 ≤ c := le_trans hs.1 hc.1.le
      have hslope_lt : pgfDeriv p c < 1 := by
        rcases hsub with hlt | ⟨heq, hnondeg⟩
        · calc pgfDeriv p c ≤ pgfDeriv p 1 := pgfDeriv_mono hp hc0 hc.2.le
            _ = gwMean p := pgfDeriv_one p
            _ < 1 := hlt
        · have h2 := exists_ge_two_of_gwMean_eq_one_nondeg hp heq hnondeg
          calc pgfDeriv p c < pgfDeriv p 1 :=
                pgfDeriv_strictMonoOn hp h2 hc0 (by norm_num) hc.2
            _ = gwMean p := pgfDeriv_one p
            _ = 1 := heq
      rw [pgf_one hp] at hslope
      rw [hslope] at hslope_lt
      have hden : 0 < 1 - s := sub_pos.mpr hs.2
      have hnum : 1 - pgf p s < 1 - s := (div_lt_one hden).mp hslope_lt
      linarith
    have hiff : ∀ r ∈ Set.Icc 0 1, pgf p r = r ↔ r = 1 := by
      intro r hr
      constructor
      · intro hfix
        by_contra hne
        have hlt1 : r < 1 := lt_of_le_of_ne hr.2 hne
        exact (hgt r ⟨hr.1, hlt1⟩).ne' hfix
      · rintro rfl; exact pgf_one hp
    obtain ⟨q, hq, hfix, _, hlim⟩ := gwIter_tendsto_fixedPoint hp
    have hq1 : q = 1 := (hiff q hq).mp hfix
    rw [hq1] at hlim
    exact ⟨hgt, hiff, hlim⟩
  · intro K p hp hm
    have h2 := exists_ge_two_of_gwMean_gt_one hp hm
    let g : ℝ → ℝ := fun s => pgf p s - s
    let g' : ℝ → ℝ := fun s => pgfDeriv p s - 1
    have hderiv : ∀ s, HasDerivAt g (g' s) s := fun s => (hasDerivAt_pgf p s).sub (hasDerivAt_id s)
    have hg0 : 0 ≤ g 0 := by simp [g, pgf_zero, hp.1]
    have hg1 : g 1 = 0 := by simp [g, pgf_one hp]
    have hg'1 : 0 < g' 1 := by simp [g', pgfDeriv_one]; linarith
    have hconv : StrictConvexOn ℝ (Set.Icc 0 1) g := by
      have hsm : StrictMonoOn g' (Set.Ici 0) := fun a ha b hb hab => by
        have := pgfDeriv_strictMonoOn hp h2 ha hb hab
        simp only [g']; linarith
      exact strictConvexOn_of_hasDerivAt_strictMono hderiv hsm
    obtain ⟨q, ⟨hqIco, hgq⟩, huniq⟩ := exists_unique_root_Ico_of_strictConvex hderiv hg0 hg1 hg'1 hconv
    have hqfix : pgf p q = q := by simp [g] at hgq; linarith
    obtain ⟨qL, hqL, hqLfix, hqLleast, hlim⟩ := gwIter_tendsto_fixedPoint hp
    have hqL_le : qL ≤ q := hqLleast q ⟨hqIco.1, hqIco.2.le⟩ hqfix
    have hqL_lt : qL < 1 := lt_of_le_of_lt hqL_le hqIco.2
    have hqL_eq : qL = q := huniq qL ⟨⟨hqL.1, hqL_lt⟩, by simp [g, hqLfix]⟩
    rw [hqL_eq] at hqLleast hlim
    have hq0_iff : q = 0 ↔ p ⟨0, Nat.succ_pos K⟩ = 0 := by
      constructor
      · intro h0; rw [← pgf_zero p, ← h0, hqfix, h0]
      · intro hp0
        exact (huniq 0 ⟨⟨le_refl 0, by norm_num⟩, by simp [g, pgf_zero]; exact hp0⟩).symm
    refine ⟨q, ⟨hqIco, hqfix, hq0_iff, hqLleast, hlim⟩, ?_⟩
    intro r ⟨hrIco, hrfix, _, _, _⟩
    exact huniq r ⟨hrIco, by simp [g, hrfix]⟩
  · intro c hc hc1
    have hgt : ∀ s ∈ Set.Ico 0 1, s < poisPgf c s := by
      intro s hs
      have hne : c * (s - 1) ≠ 0 := mul_ne_zero hc.ne' (sub_ne_zero.mpr hs.2.ne)
      have hexp := Real.add_one_lt_exp hne
      have hle : s - 1 ≤ c * (s - 1) := by
        have : 0 ≤ (1 - c) * (1 - s) := mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hs.2.le)
        linarith
      unfold poisPgf; linarith
    have hiff : ∀ r ∈ Set.Icc 0 1, poisPgf c r = r ↔ r = 1 := by
      intro r hr
      constructor
      · intro hfix
        by_contra hne
        exact (hgt r ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩).ne' hfix
      · rintro rfl; simp [poisPgf]
    have hmem : ∀ t, poisIter c t ∈ Set.Icc 0 1 := by
      intro t; induction t with
      | zero => simp [poisIter]
      | succ t ih =>
        refine ⟨(Real.exp_pos _).le, ?_⟩
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr ih.2))
    have hmono : Monotone (poisIter c) := by
      refine monotone_nat_of_le_succ fun t => ?_
      induction t with
      | zero => exact (Real.exp_pos _).le
      | succ t ih =>
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ih 1) hc.le)
    have hbdd : BddAbove (Set.range (poisIter c)) :=
      ⟨1, by rintro _ ⟨t, rfl⟩; exact (hmem t).2⟩
    set q := ⨆ t : ℕ, poisIter c t
    have hlim : Tendsto (poisIter c) atTop (nhds q) := tendsto_atTop_ciSup hmono hbdd
    have hq0 : 0 ≤ q := le_trans (hmem 0).1 (le_ciSup hbdd 0)
    have hq1 : q ≤ 1 := ciSup_le fun t => (hmem t).2
    have hcont : Continuous (poisPgf c) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
    have hfix : poisPgf c q = q :=
      tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hlim)
        ((tendsto_add_atTop_iff_nat 1).mpr hlim)
    have hq_eq : q = 1 := (hiff q ⟨hq0, hq1⟩).mp hfix
    rw [hq_eq] at hlim
    exact ⟨hgt, hiff, hlim⟩
  · intro c hc
    let g : ℝ → ℝ := fun s => poisPgf c s - s
    let g' : ℝ → ℝ := fun s => c * Real.exp (c * (s - 1)) - 1
    have hderiv : ∀ s, HasDerivAt g (g' s) s := by
      intro s
      have h1 : HasDerivAt (fun x => c * (x - 1)) c s := by
        simpa using ((hasDerivAt_id s).sub_const 1).const_mul c
      exact (Real.hasDerivAt_exp _).comp s h1 |>.sub (hasDerivAt_id s) |>.congr_deriv (by ring)
    have hg0 : 0 ≤ g 0 := by simp [g, poisPgf, (Real.exp_pos _).le]
    have hg1 : g 1 = 0 := by simp [g, poisPgf]
    have hg'1 : 0 < g' 1 := by simp [g']; linarith
    have hsm : StrictMonoOn g' (Set.Ici 0) := by
      intro a _ b _ hab
      simp only [g']
      have : Real.exp (c * (a - 1)) < Real.exp (c * (b - 1)) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      nlinarith
    have hconv := strictConvexOn_of_hasDerivAt_strictMono (b := 1) hderiv hsm
    obtain ⟨q, ⟨hqIco, hgq⟩, huniq⟩ := exists_unique_root_Ico_of_strictConvex hderiv hg0 hg1 hg'1 hconv
    have hqfix : poisPgf c q = q := by simp [g] at hgq; linarith
    have hqpos : 0 < q := by
      rw [← hqfix]; exact Real.exp_pos _
    have hiter_le : ∀ r ∈ Set.Icc 0 1, poisPgf c r = r → ∀ t, poisIter c t ≤ r := by
      intro r hr hrf t; induction t with
      | zero => exact hr.1
      | succ t ih =>
        calc poisPgf c (poisIter c t) ≤ poisPgf c r :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ih 1) (by linarith))
          _ = r := hrf
    have hmono : Monotone (poisIter c) := by
      refine monotone_nat_of_le_succ fun t => ?_
      induction t with
      | zero => exact (Real.exp_pos _).le
      | succ t ih =>
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ih 1) (by linarith))
    have hbdd : BddAbove (Set.range (poisIter c)) :=
      ⟨q, by rintro _ ⟨t, rfl⟩; exact hiter_le q ⟨hqIco.1, hqIco.2.le⟩ hqfix t⟩
    set qL := ⨆ t : ℕ, poisIter c t
    have hlim : Tendsto (poisIter c) atTop (nhds qL) := tendsto_atTop_ciSup hmono hbdd
    have hqL0 : 0 ≤ qL := le_trans (by simp [poisIter]) (le_ciSup hbdd 0)
    have hqL_le : qL ≤ q := ciSup_le fun t => hiter_le q ⟨hqIco.1, hqIco.2.le⟩ hqfix t
    have hcont : Continuous (poisPgf c) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
    have hqLfix : poisPgf c qL = qL :=
      tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hlim)
        ((tendsto_add_atTop_iff_nat 1).mpr hlim)
    have hqL_eq : qL = q :=
      huniq qL ⟨⟨hqL0, lt_of_le_of_lt hqL_le hqIco.2⟩, by simp [g, hqLfix]⟩
    rw [hqL_eq] at hlim
    have hleast : ∀ r ∈ Set.Icc 0 1, poisPgf c r = r → q ≤ r := fun r hr hrf => by
      rw [← hqL_eq]; exact ciSup_le fun t => hiter_le r hr hrf t
    refine ⟨q, ⟨⟨hqpos, hqIco.2⟩, hqfix, hleast, hlim⟩, ?_⟩
    intro r ⟨hrIoo, hrfix, _, _⟩
    exact huniq r ⟨⟨hrIoo.1.le, hrIoo.2⟩, by simp [g, hrfix]⟩

/-- **Role-2 Degenerate Exception Witness**: deterministic single-child `p = ![0, 1, 0]` has
mean `m = 1` yet `pgf p s = s`, so `q_t = 0 → 0 ≠ 1`! -/
lemma gw_p1_eq_one_exception :
    let p : Fin 3 → ℝ := ![0, 1, 0]
    IsOffspringPMF p ∧ gwMean p = 1 ∧ (∀ s, pgf p s = s) ∧
      (∀ t, gwIter p t = 0) ∧ Tendsto (gwIter p) atTop (nhds 0) := by
  intro p
  have hpmf : IsOffspringPMF p := ⟨fun k => by fin_cases k <;> norm_num [p],
    by simp [Fin.sum_univ_three, p]⟩
  have hm : gwMean p = 1 := by simp [gwMean, Fin.sum_univ_three, p]
  have hpgf : ∀ s, pgf p s = s := fun s => by simp [pgf, Fin.sum_univ_three, p]
  have hiter : ∀ t, gwIter p t = 0 := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => simp [gwIter, hpgf, ih]
  refine ⟨hpmf, hm, hpgf, hiter, ?_⟩
  have hfn : gwIter p = fun _ => (0 : ℝ) := funext hiter
  rw [hfn]; exact tendsto_const_nhds

/-! ## Section 2: Queueing Theory — `M/M/1`, `M/M/c` Erlang-C, Little's Law & Burke Reversibility -/

private lemma tendsto_zero_of_hasSum_nonneg {f : ℕ → ℝ} {a : ℝ}
    (hf : ∀ n, 0 ≤ f n) (h : HasSum f a) : Tendsto f atTop (nhds 0) := by
  have ht := (hasSum_iff_tendsto_nat_of_nonneg hf a).mp h
  have hshift := (tendsto_add_atTop_iff_nat 1).mpr ht
  have hdiff := hshift.sub ht
  rw [sub_self] at hdiff
  refine hdiff.congr fun n => ?_
  rw [Finset.sum_range_succ]; ring

/-- Stationary distribution of an `M/M/1` queue with traffic intensity `ρ = λ / μ`. -/
def mm1Pi (ρ : ℝ) (n : ℕ) : ℝ := (1 - ρ) * ρ ^ n

/-- Unnormalized stationary weights of an `M/M/c` queue with offered load `a = λ / μ`. -/
noncomputable def mmcWeight (c : ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  if n < c then a ^ n / (Nat.factorial n : ℝ)
  else a ^ n / ((Nat.factorial c : ℝ) * (c : ℝ) ^ (n - c))

/-- Exact normalization constant of an `M/M/c` queue (`a / c < 1`). -/
noncomputable def mmcZ (c : ℕ) (a : ℝ) : ℝ :=
  (∑ k ∈ Finset.range c, a ^ k / (Nat.factorial k : ℝ)) +
    (a ^ c / (Nat.factorial c : ℝ)) / (1 - a / c)

/-- Stationary distribution of an `M/M/c` queue. -/
noncomputable def mmcPi (c : ℕ) (a : ℝ) (n : ℕ) : ℝ := mmcWeight c a n / mmcZ c a

/-- Erlang-C probability that an arriving customer must wait (all `c` servers busy). -/
noncomputable def erlangC (c : ℕ) (a : ℝ) : ℝ :=
  ((a ^ c / (Nat.factorial c : ℝ)) / (1 - a / c)) / mmcZ c a

/-- `M/M/c` transition rate `Q(m, n)` (birth `λ`, death `min(m, c) * μ`). -/
def mmcRate (c : ℕ) (lam μ : ℝ) (m n : ℕ) : ℝ :=
  if n = m + 1 then lam
  else if m = n + 1 then (min m c : ℝ) * μ
  else 0

/-- Elementary binomial lower bounds for showing `n * ρ^n → 0` and `n² * ρ^n → 0`. -/
private lemma one_add_mul_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]; push_cast
    have hmul : (1 + (n : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ n * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg δ)]

private lemma choose2_mul_sq_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := one_add_mul_le_pow hδ n
    rw [pow_succ (1 + δ)]; push_cast
    have hmul : (1 + (n : ℝ) * δ) * δ ≤ (1 + δ) ^ n * δ :=
      mul_le_mul_of_nonneg_right h1 hδ
    have halg : ((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) / 2 * δ ^ 2 =
        (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 + (n : ℝ) * δ ^ 2 := by ring
    linarith [ih, hmul, hδ]

private lemma choose3_mul_cube_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 * δ ^ 3 ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 := choose2_mul_sq_le_pow hδ n
    rw [pow_succ (1 + δ)]; push_cast
    have hmul : (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 * δ ≤ (1 + δ) ^ n * δ :=
      mul_le_mul_of_nonneg_right h2 hδ
    have halg : ((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) * ((n : ℝ) + 1 - 2) / 6 * δ ^ 3 =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 * δ ^ 3 +
          (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2 * δ := by ring
    linarith [ih, hmul]

private lemma tendsto_nat_sq_mul_pow_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ρ ^ n) atTop (nhds 0) := by
  rcases eq_or_lt_of_le hρ0 with rfl | hpos
  · refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn => ?_
    simp [zero_pow (Nat.one_le_iff_ne_zero.mp hn)]
  · set δ := (1 - ρ) / ρ
    have hδ : 0 < δ := div_pos (sub_pos.mpr hρ1) hpos
    have hinv : 1 + δ = ρ⁻¹ := by simp [δ]; field_simp; ring
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max 4 (24 / (ε * δ ^ 3)))
    refine ⟨N, fun n hn => ?_⟩
    have hn3 : (4 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN (by exact_mod_cast hn))
    have hnε : 24 / (ε * δ ^ 3) < (n : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN (by exact_mod_cast hn))
    have hlow : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 * δ ^ 3 ≤ (ρ ^ n)⁻¹ := by
      rw [← inv_pow, ← hinv]; exact choose3_mul_cube_le_pow hδ.le n
    have hlow_simp : (n : ℝ) ^ 3 / 24 * δ ^ 3 ≤ (ρ ^ n)⁻¹ := by
      have ha : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
      have hb : (n : ℝ) / 2 ≤ (n : ℝ) - 2 := by linarith
      have hprod : ((n : ℝ) / 2) * ((n : ℝ) / 2) ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) :=
        mul_le_mul ha hb (by linarith) (by linarith)
      have hcube : (n : ℝ) ^ 3 / 24 ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
        have := mul_le_mul_of_nonneg_left hprod (by linarith : 0 ≤ (n : ℝ))
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right hcube (pow_pos hδ 3).le) hlow
    have hρn : 0 < ρ ^ n := pow_pos hpos n
    have hbound : (n : ℝ) ^ 2 * ρ ^ n ≤ 24 / ((n : ℝ) * δ ^ 3) := by
      have hmul : (n : ℝ) ^ 3 / 24 * δ ^ 3 * ρ ^ n ≤ 1 := by
        calc (n : ℝ) ^ 3 / 24 * δ ^ 3 * ρ ^ n ≤ (ρ ^ n)⁻¹ * ρ ^ n :=
              mul_le_mul_of_nonneg_right hlow_simp hρn.le
          _ = 1 := inv_mul_cancel₀ hρn.ne'
      have hden : 0 < (n : ℝ) * δ ^ 3 := mul_pos (by linarith) (pow_pos hδ 3)
      rw [le_div_iff₀ hden]; linarith
    have hltε : 24 / ((n : ℝ) * δ ^ 3) < ε := by
      have hden : 0 < (n : ℝ) * δ ^ 3 := mul_pos (by linarith) (pow_pos hδ 3)
      have hεden : 0 < ε * δ ^ 3 := mul_pos hε (pow_pos hδ 3)
      rw [div_lt_iff₀ hden]
      have := (div_lt_iff₀ hεden).mp hnε
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _) hρn.le)]
    exact lt_of_le_of_lt hbound hltε

private lemma tendsto_nat_mul_pow_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * ρ ^ n) atTop (nhds 0) := by
  refine squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hρ0 n))
    (fun n => ?_) (tendsto_nat_sq_mul_pow_zero hρ0 hρ1)
  have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    cases n with
    | zero => simp
    | succ m => push_cast; nlinarith
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg hρ0 n)

private lemma mm1_first_moment_partial (ρ : ℝ) (N : ℕ) :
    (1 - ρ) * (∑ n ∈ Finset.range (N + 1), (n : ℝ) * ρ ^ n) =
      (∑ n ∈ Finset.range (N + 1), ρ ^ n) - 1 - (N : ℝ) * ρ ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun n => ρ ^ n)]
    rw [mul_add, ih]
    push_cast
    ring

private lemma mm1_falling2_partial (ρ : ℝ) (N : ℕ) :
    (1 - ρ) * (∑ n ∈ Finset.range (N + 1), (n : ℝ) * ((n : ℝ) - 1) * ρ ^ n) =
      2 * ρ * (∑ n ∈ Finset.range N, (n : ℝ) * ρ ^ n) -
        (N : ℝ) * ((N : ℝ) - 1) * ρ ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun n => (n : ℝ) * ρ ^ n)]
    rw [mul_add, ih]
    push_cast
    ring

private lemma mm1_hasSum_first_moment {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun n : ℕ => (n : ℝ) * mm1Pi ρ n) (ρ / (1 - ρ)) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hgeom : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), ρ ^ n) atTop (nhds (1 - ρ)⁻¹) :=
    (tendsto_add_atTop_iff_nat 1).mpr
      ((hasSum_iff_tendsto_nat_of_nonneg (fun n => pow_nonneg hρ0 n) (1 - ρ)⁻¹).mp
        (hasSum_geometric_of_lt_one hρ0 hρ1))
  have htail : Tendsto (fun N : ℕ => (N : ℝ) * ρ ^ (N + 1)) atTop (nhds 0) := by
    have := (tendsto_nat_mul_pow_zero hρ0 hρ1).mul_const ρ
    simpa [pow_succ, mul_assoc] using this
  have hlim_rhs :
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.range (N + 1), ρ ^ n) - 1 - (N : ℝ) * ρ ^ (N + 1))
        atTop (nhds (ρ / (1 - ρ))) := by
    convert (hgeom.sub tendsto_const_nhds).sub htail using 1
    field_simp; ring
  have hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), (n : ℝ) * mm1Pi ρ n)
      atTop (nhds (ρ / (1 - ρ))) := by
    refine hlim_rhs.congr fun N => ?_
    rw [← mm1_first_moment_partial ρ N, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by unfold mm1Pi; ring
  exact (hasSum_iff_tendsto_nat_of_nonneg
    (fun n => mul_nonneg (Nat.cast_nonneg n) (mul_nonneg h1ρ.le (pow_nonneg hρ0 n)))
    (ρ / (1 - ρ))).mpr ((tendsto_add_atTop_iff_nat 1).mp hlim)

private lemma mm1_hasSum_falling2 {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * mm1Pi ρ n) (2 * ρ ^ 2 / (1 - ρ) ^ 2) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hfirst : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (n : ℝ) * ρ ^ n)
      atTop (nhds (ρ / (1 - ρ) ^ 2)) := by
    have h := (hasSum_iff_tendsto_nat_of_nonneg
      (fun n => mul_nonneg (Nat.cast_nonneg n) (mul_nonneg h1ρ.le (pow_nonneg hρ0 n)))
      (ρ / (1 - ρ))).mp (mm1_hasSum_first_moment hρ0 hρ1)
    have hdiv := h.const_mul (1 - ρ)⁻¹
    convert hdiv using 1
    · funext N; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by field_simp
    · field_simp
  have htail : Tendsto (fun N : ℕ => (N : ℝ) * ((N : ℝ) - 1) * ρ ^ (N + 1)) atTop (nhds 0) := by
    have hsq := (tendsto_nat_sq_mul_pow_zero hρ0 hρ1).mul_const ρ
    have hlin := (tendsto_nat_mul_pow_zero hρ0 hρ1).mul_const ρ
    convert hsq.sub hlin using 1
    · funext N; rw [pow_succ]; ring
    · ring
  have hlim_rhs :
      Tendsto (fun N : ℕ => 2 * ρ * (∑ n ∈ Finset.range N, (n : ℝ) * ρ ^ n) -
        (N : ℝ) * ((N : ℝ) - 1) * ρ ^ (N + 1)) atTop (nhds (2 * ρ ^ 2 / (1 - ρ) ^ 2)) := by
    convert (hfirst.const_mul (2 * ρ)).sub htail using 1
    congr 1; ring
  have hlim : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range (N + 1), (n : ℝ) * ((n : ℝ) - 1) * mm1Pi ρ n)
      atTop (nhds (2 * ρ ^ 2 / (1 - ρ) ^ 2)) := by
    refine hlim_rhs.congr fun N => ?_
    rw [← mm1_falling2_partial ρ N, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by unfold mm1Pi; ring
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * mm1Pi ρ n := by
    intro n
    have hkk : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      cases n with
      | zero => simp
      | succ m => push_cast; nlinarith
    exact mul_nonneg hkk (mul_nonneg h1ρ.le (pow_nonneg hρ0 n))
  exact (hasSum_iff_tendsto_nat_of_nonneg hnn (2 * ρ ^ 2 / (1 - ρ) ^ 2)).mpr
    ((tendsto_add_atTop_iff_nat 1).mp hlim)

lemma mmcWeight_detailed_balance {c : ℕ} {lam μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) (n : ℕ) :
    mmcWeight c (lam / μ) n * lam =
      mmcWeight c (lam / μ) (n + 1) * ((min (n + 1) c : ℝ) * μ) := by
  set a := lam / μ
  have hlam : lam = a * μ := (div_mul_cancel₀ lam hμ.ne').symm
  by_cases h1 : n + 1 < c
  · have hn : n < c := Nat.lt_of_succ_lt h1
    have hmin : min ((n : ℝ) + 1) (c : ℝ) = (n : ℝ) + 1 :=
      min_eq_left (by exact_mod_cast h1.le)
    simp only [mmcWeight, hn, h1, ite_true, hmin]
    have hfac : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
      have := Nat.factorial_succ n
      exact_mod_cast this
    have hfac0 : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn10 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [hfac, pow_succ, hlam]
    field_simp
  · have hge : c ≤ n + 1 := Nat.le_of_not_lt h1
    by_cases h2 : n < c
    · have heq : n + 1 = c := by omega
      subst heq
      simp only [mmcWeight, h2, lt_irrefl, ite_false, ite_true, Nat.sub_self, pow_zero, mul_one]
      have hmin' : min ((n : ℝ) + 1) ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
        push_cast; exact min_self _
      rw [hmin']
      have hfac : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
        have := Nat.factorial_succ n
        exact_mod_cast this
      have hfac0 : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have hn10 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [hfac, pow_succ, hlam]
      field_simp
    · have hge' : c ≤ n := Nat.le_of_not_lt h2
      have hsub : n + 1 - c = (n - c) + 1 := by omega
      simp only [mmcWeight, h2, h1, ite_false, hsub]
      have hmin' : min ((n : ℝ) + 1) (c : ℝ) = (c : ℝ) :=
        min_eq_right (by exact_mod_cast hge)
      rw [hmin']
      have hfac0 : (Nat.factorial c : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero c
      have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
      rw [pow_succ, pow_succ, hlam]
      field_simp

lemma mmcWeight_hasSum {c : ℕ} {a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hρ1 : a / c < 1) :
    HasSum (mmcWeight c a) (mmcZ c a) := by
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hρ0 : 0 ≤ a / c := div_nonneg ha hcpos.le
  have hnn : ∀ n, 0 ≤ mmcWeight c a n := fun n => by
    unfold mmcWeight; split_ifs <;> positivity
  have htail_eq : ∀ k : ℕ,
      mmcWeight c a (c + k) = (a ^ c / (Nat.factorial c : ℝ)) * (a / c) ^ k := by
    intro k
    have hnot : ¬ (c + k < c) := by omega
    simp only [mmcWeight, hnot, ite_false, Nat.add_sub_cancel_left]
    rw [pow_add, div_pow]
    ring
  have hgeom : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (a / c) ^ k)
      atTop (nhds (1 - a / c)⁻¹) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun k => pow_nonneg hρ0 k) (1 - a / c)⁻¹).mp
      (hasSum_geometric_of_lt_one hρ0 hρ1)
  have hlim_shift : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + c), mmcWeight c a n)
      atTop (nhds (mmcZ c a)) := by
    have hlim_rhs : Tendsto (fun N : ℕ =>
        (∑ k ∈ Finset.range c, a ^ k / (Nat.factorial k : ℝ)) +
          (a ^ c / (Nat.factorial c : ℝ)) * (∑ k ∈ Finset.range N, (a / c) ^ k))
        atTop (nhds (mmcZ c a)) := by
      unfold mmcZ
      simpa [div_eq_mul_inv] using (tendsto_const_nhds.add (hgeom.const_mul (a ^ c / (Nat.factorial c : ℝ))))
    refine hlim_rhs.congr fun N => ?_
    rw [Nat.add_comm N c, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      simp [mmcWeight, Finset.mem_range.mp hk]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => (htail_eq k).symm
  exact (hasSum_iff_tendsto_nat_of_nonneg hnn (mmcZ c a)).mpr
    ((tendsto_add_atTop_iff_nat c).mp hlim_shift)

/-- **Sample-Path Little's Law**: for any finite set of jobs `J` arriving at `a i` and departing
at `d i` within `[0, T]` (`T > 0`), the time-average occupancy equals `(arrival rate) × (mean
sojourn time)` identically as an exact `intervalIntegral` equality. -/
lemma sample_path_little_law {ι : Type*} (J : Finset ι) (a d : ι → ℝ) {T : ℝ}
    (hT : 0 < T) (hbounds : ∀ i ∈ J, 0 ≤ a i ∧ a i ≤ d i ∧ d i ≤ T) :
    let jobInd (i : ι) (t : ℝ) : ℝ := if a i < t ∧ t ≤ d i then 1 else 0
    let occ (t : ℝ) : ℝ := ∑ i ∈ J, jobInd i t
    (∫ t in (0 : ℝ)..T, occ t) = ∑ i ∈ J, (d i - a i) ∧
    (J.card ≠ 0 →
      (1 / T) * (∫ t in (0 : ℝ)..T, occ t) =
        ((J.card : ℝ) / T) * ((∑ i ∈ J, (d i - a i)) / (J.card : ℝ))) := by
  intro jobInd occ
  have hjob_int : ∀ i ∈ J, IntervalIntegrable (jobInd i) MeasureTheory.volume 0 T := by
    intro i hi
    obtain ⟨h0a, had, hdT⟩ := hbounds i hi
    have hIoc_ne : ∀ u v : ℝ, MeasureTheory.volume (Set.Ioc u v) ≠ ⊤ := fun u v => by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hi1 : IntervalIntegrable (jobInd i) MeasureTheory.volume 0 (a i) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h0a]
      refine (MeasureTheory.integrableOn_const (hs := hIoc_ne 0 (a i)) (C := (0 : ℝ))).congr_fun ?_ measurableSet_Ioc
      intro t ht; simp [jobInd, not_lt.mpr ht.2]
    have hi2 : IntervalIntegrable (jobInd i) MeasureTheory.volume (a i) (d i) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le had]
      refine (MeasureTheory.integrableOn_const (hs := hIoc_ne (a i) (d i)) (C := (1 : ℝ))).congr_fun ?_ measurableSet_Ioc
      intro t ht; simp [jobInd, ht.1, ht.2]
    have hi3 : IntervalIntegrable (jobInd i) MeasureTheory.volume (d i) T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hdT]
      refine (MeasureTheory.integrableOn_const (hs := hIoc_ne (d i) T) (C := (0 : ℝ))).congr_fun ?_ measurableSet_Ioc
      intro t ht; simp [jobInd, not_le.mpr ht.1]
    exact (hi1.trans hi2).trans hi3
  have hjob_val : ∀ i ∈ J, (∫ t in (0 : ℝ)..T, jobInd i t) = d i - a i := by
    intro i hi
    obtain ⟨h0a, had, hdT⟩ := hbounds i hi
    have hIoc_ne : ∀ u v : ℝ, MeasureTheory.volume (Set.Ioc u v) ≠ ⊤ := fun u v => by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hi1 : IntervalIntegrable (jobInd i) MeasureTheory.volume 0 (a i) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h0a]
      refine (MeasureTheory.integrableOn_const (hs := hIoc_ne 0 (a i)) (C := (0 : ℝ))).congr_fun ?_ measurableSet_Ioc
      intro t ht; simp [jobInd, not_lt.mpr ht.2]
    have hi2 : IntervalIntegrable (jobInd i) MeasureTheory.volume (a i) (d i) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le had]
      refine (MeasureTheory.integrableOn_const (hs := hIoc_ne (a i) (d i)) (C := (1 : ℝ))).congr_fun ?_ measurableSet_Ioc
      intro t ht; simp [jobInd, ht.1, ht.2]
    have hi3 : IntervalIntegrable (jobInd i) MeasureTheory.volume (d i) T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hdT]
      refine (MeasureTheory.integrableOn_const (hs := hIoc_ne (d i) T) (C := (0 : ℝ))).congr_fun ?_ measurableSet_Ioc
      intro t ht; simp [jobInd, not_le.mpr ht.1]
    have hv1 : (∫ t in (0 : ℝ)..a i, jobInd i t) = 0 := by
      rw [intervalIntegral.integral_of_le h0a]
      have hEq : Set.EqOn (jobInd i) (fun _ => (0 : ℝ)) (Set.Ioc 0 (a i)) :=
        fun t ht => if_neg (fun h => (not_lt.mpr ht.2) h.1)
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hEq]
      simp
    have hv2 : (∫ t in a i..d i, jobInd i t) = d i - a i := by
      rw [intervalIntegral.integral_of_le had]
      have hEq : Set.EqOn (jobInd i) (fun _ => (1 : ℝ)) (Set.Ioc (a i) (d i)) :=
        fun t ht => if_pos ⟨ht.1, ht.2⟩
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hEq,
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
        MeasureTheory.Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr had)]
    have hv3 : (∫ t in d i..T, jobInd i t) = 0 := by
      rw [intervalIntegral.integral_of_le hdT]
      have hEq : Set.EqOn (jobInd i) (fun _ => (0 : ℝ)) (Set.Ioc (d i) T) :=
        fun t ht => if_neg (fun h => (not_le.mpr ht.1) h.2)
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hEq]
      simp
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hv1, hv2, hv3]
    ring
  have hsum : (∫ t in (0 : ℝ)..T, occ t) = ∑ i ∈ J, (d i - a i) := by
    calc (∫ t in (0 : ℝ)..T, ∑ i ∈ J, jobInd i t)
        = ∑ i ∈ J, (∫ t in (0 : ℝ)..T, jobInd i t) :=
          intervalIntegral.integral_finset_sum hjob_int
      _ = ∑ i ∈ J, (d i - a i) := Finset.sum_congr rfl hjob_val
  refine ⟨hsum, fun hne => ?_⟩
  rw [hsum]
  have hcard : (J.card : ℝ) ≠ 0 := by exact_mod_cast hne
  field_simp

/-- **Theorem 2 (`M/M/1`, `M/M/c` Erlang-C, Little's Law & Burke's Theorem)**:
Proves detailed balance, exact stability threshold `ρ < 1` (with non-existence for `ρ ≥ 1`),
`M/M/1` exact mean `L`, variance `Var`, `W`, `L_q`, `W_q`, Little's Law, `M/M/c` Erlang-C exact
normalization & queueing metrics, mean departure flux `= λ`, and exact finite-path CTMC
time-reversibility (Kelly's proof of Burke's theorem). -/
theorem queueing_mm1_mmc_and_little_law :
    (∀ (lam μ : ℝ), 0 < lam → 0 < μ →
      let ρ := lam / μ
      (∀ n, mm1Pi ρ n * lam = mm1Pi ρ (n + 1) * μ) ∧
      (ρ < 1 →
        HasSum (mm1Pi ρ) 1 ∧
        HasSum (fun n : ℕ => (n : ℝ) * mm1Pi ρ n) (ρ / (1 - ρ)) ∧
        HasSum (fun n : ℕ => ((n : ℝ) - ρ / (1 - ρ)) ^ 2 * mm1Pi ρ n) (ρ / (1 - ρ) ^ 2) ∧
        HasSum (fun n : ℕ => mm1Pi ρ n * (if 0 < n then μ else 0)) lam ∧
        (let L := ρ / (1 - ρ); let W := 1 / (μ - lam)
         let Lq := ρ ^ 2 / (1 - ρ); let Wq := ρ / (μ - lam)
         L = lam * W ∧ Lq = lam * Wq ∧ W = Wq + 1 / μ ∧ L = Lq + ρ)) ∧
      (1 ≤ ρ → ¬ ∃ π : ℕ → ℝ, (∀ n, 0 ≤ π n) ∧
        (∀ n, π n * lam = π (n + 1) * μ) ∧ HasSum π 1)) ∧
    (∀ (c : ℕ) (lam μ : ℝ), 0 < c → 0 < lam → 0 < μ →
      let a := lam / μ; let ρ := lam / ((c : ℝ) * μ)
      (∀ n, mmcWeight c a n * lam = mmcWeight c a (n + 1) * ((min (n + 1) c : ℝ) * μ)) ∧
      (ρ < 1 →
        0 < mmcZ c a ∧
        HasSum (mmcPi c a) 1 ∧
        HasSum (fun n : ℕ => mmcPi c a (c + n)) (erlangC c a) ∧
        HasSum (fun n : ℕ => mmcPi c a n * ((min n c : ℝ) * μ)) lam ∧
        (let Lq := erlangC c a * ρ / (1 - ρ); let L := Lq + a
         L = lam * (L / lam) ∧ Lq = lam * (Lq / lam))) ∧
      (1 ≤ ρ → ¬ ∃ π : ℕ → ℝ, (∀ n, 0 ≤ π n) ∧
        (∀ n, π n * lam = π (n + 1) * ((min (n + 1) c : ℝ) * μ)) ∧ HasSum π 1) ∧
      (∀ m n : ℕ, mmcWeight c a m * mmcRate c lam μ m n =
        mmcWeight c a n * mmcRate c lam μ n m) ∧
      (∀ (path : List ℕ) (s₀ s₁ : ℕ),
        mmcWeight c a s₀ * (List.zipWith (mmcRate c lam μ) (s₀ :: path) (path ++ [s₁])).prod =
        mmcWeight c a s₁ * (List.zipWith (mmcRate c lam μ) (s₁ :: path.reverse) (path.reverse ++ [s₀])).prod)) := by
  refine ⟨?_, ?_⟩
  · intro lam μ hlam hμ ρ
    have hρ0 : 0 < ρ := div_pos hlam hμ
    refine ⟨?_, ?_, ?_⟩
    · intro n; unfold mm1Pi; rw [pow_succ]; simp only [ρ]; field_simp
    · intro hρ1
      have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
      have hsum1 : HasSum (mm1Pi ρ) 1 := by
        have h := (hasSum_geometric_of_lt_one hρ0.le hρ1).mul_left (1 - ρ)
        rwa [mul_inv_cancel₀ h1ρ.ne'] at h
      have hmean := mm1_hasSum_first_moment hρ0.le hρ1
      have hfall := mm1_hasSum_falling2 hρ0.le hρ1
      have hsq : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * mm1Pi ρ n) (ρ * (1 + ρ) / (1 - ρ) ^ 2) := by
        have h := hfall.add hmean
        convert h using 1
        · funext n; ring
        · field_simp; ring
      have hvar : HasSum (fun n : ℕ => ((n : ℝ) - ρ / (1 - ρ)) ^ 2 * mm1Pi ρ n)
          (ρ / (1 - ρ) ^ 2) := by
        set L := ρ / (1 - ρ)
        have h := (hsq.sub (hmean.mul_left (2 * L))).add (hsum1.mul_left (L ^ 2))
        convert h using 1
        · funext n; ring
        · simp only [L]; field_simp; ring
      have hflux : HasSum (fun n : ℕ => mm1Pi ρ n * (if 0 < n then μ else 0)) lam := by
        have hμlam : μ - lam ≠ 0 := by
          have := (div_lt_one hμ).mp hρ1; linarith
        have h := (hasSum_geometric_of_lt_one hρ0.le hρ1).mul_left ((1 - ρ) * ρ * μ)
        have hval : (1 - ρ) * ρ * μ * (1 - ρ)⁻¹ = lam := by
          simp only [ρ]; field_simp
        rw [hval] at h
        have hg := (hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity) lam).mp h
        have hlim : Tendsto (fun N : ℕ =>
            ∑ n ∈ Finset.range (N + 1), mm1Pi ρ n * (if 0 < n then μ else 0)) atTop (nhds lam) := by
          refine hg.congr fun N => ?_
          rw [Finset.sum_range_succ']
          simp only [lt_self_iff_false, ite_false, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Nat.succ_pos, ite_true, mm1Pi, pow_succ]
          ring
        exact (hasSum_iff_tendsto_nat_of_nonneg (fun n => by
          unfold mm1Pi; split_ifs <;> positivity) lam).mpr ((tendsto_add_atTop_iff_nat 1).mp hlim)
      have hμlam : μ - lam ≠ 0 := by
        have : lam < μ := by
          have := (div_lt_one hμ).mp hρ1; exact this
        linarith
      have hlittle : ρ / (1 - ρ) = lam * (1 / (μ - lam)) ∧
          ρ ^ 2 / (1 - ρ) = lam * (ρ / (μ - lam)) ∧
          1 / (μ - lam) = ρ / (μ - lam) + 1 / μ ∧
          ρ / (1 - ρ) = ρ ^ 2 / (1 - ρ) + ρ := by
        simp only [ρ]; refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
      exact ⟨hsum1, hmean, hvar, hflux, hlittle⟩
    · intro hρ1 ⟨π, hπ0, hdb, hsum⟩
      have hge : ∀ n, π 0 ≤ π n := fun n => by
        induction n with
        | zero => exact le_refl _
        | succ n ih =>
          have hstep : π n ≤ π (n + 1) := by
            have := hdb n
            have hlam_ge : μ ≤ lam := (one_le_div hμ).mp hρ1
            nlinarith [hπ0 n, hπ0 (n + 1)]
          exact le_trans ih hstep
      have htend := tendsto_zero_of_hasSum_nonneg hπ0 hsum
      have hπ0_eq : π 0 = 0 := by
        by_contra hne
        have hpos : 0 < π 0 := lt_of_le_of_ne (hπ0 0) (Ne.symm hne)
        have hev := (Metric.tendsto_atTop.mp htend) (π 0) hpos
        obtain ⟨N, hN⟩ := hev
        have hlt := hN N (le_refl N)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hπ0 N)] at hlt
        linarith [hge N]
      have hall0 : ∀ n, π n = 0 := fun n => by
        induction n with
        | zero => exact hπ0_eq
        | succ n ih =>
          have := hdb n; rw [ih, zero_mul] at this
          exact (mul_eq_zero.mp this.symm).resolve_right hμ.ne'
      have hzero : HasSum π 0 := by rw [show π = 0 from funext hall0]; exact hasSum_zero
      exact zero_ne_one (hzero.unique hsum)
  · intro c lam μ hc hlam hμ a ρ
    have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have ha0 : 0 < a := div_pos hlam hμ
    have hρeq : a / c = ρ := by simp [a, ρ, div_div]; ring
    have hdb : ∀ n, mmcWeight c a n * lam =
        mmcWeight c a (n + 1) * ((min (n + 1) c : ℝ) * μ) :=
      mmcWeight_detailed_balance hc hμ
    have hrev : ∀ m n : ℕ, mmcWeight c a m * mmcRate c lam μ m n =
        mmcWeight c a n * mmcRate c lam μ n m := by
      intro m n
      unfold mmcRate
      by_cases h1 : n = m + 1
      · subst h1
        have hne : ¬ (m = m + 1 + 1) := by omega
        simp [hne, hdb m]
      · by_cases h2 : m = n + 1
        · subst h2
          have hne : ¬ (n = n + 1 + 1) := by omega
          simp [hne, (hdb n).symm]
        · simp [h1, h2]
    refine ⟨hdb, ?_, ?_, hrev, ?_⟩
    · intro hρ1
      have hac1 : a / c < 1 := by rwa [hρeq]
      have hZ_sum := mmcWeight_hasSum hc ha0.le hac1
      have hZpos : 0 < mmcZ c a := by
        unfold mmcZ
        have h1 : 0 ≤ ∑ k ∈ Finset.range c, a ^ k / (Nat.factorial k : ℝ) :=
          Finset.sum_nonneg fun k _ => by positivity
        have h2 : 0 < (a ^ c / (Nat.factorial c : ℝ)) / (1 - a / c) := by
          have : 0 < 1 - a / c := sub_pos.mpr hac1
          positivity
        linarith
      have hsum1 : HasSum (mmcPi c a) 1 := by
        have h := hZ_sum.div_const (mmcZ c a)
        rwa [div_self hZpos.ne'] at h
      have htail : HasSum (fun n : ℕ => mmcPi c a (c + n)) (erlangC c a) := by
        have h := (hasSum_geometric_of_lt_one (div_nonneg ha0.le hcpos.le) hac1).mul_left
          ((a ^ c / (Nat.factorial c : ℝ)) / mmcZ c a)
        convert h using 1
        · funext n
          have hnot : ¬ (c + n < c) := by omega
          simp only [mmcPi, mmcWeight, hnot, ite_false, Nat.add_sub_cancel_left]
          rw [pow_add, div_pow]; ring
        · unfold erlangC; ring
      have hflux : HasSum (fun n : ℕ => mmcPi c a n * ((min n c : ℝ) * μ)) lam := by
        have hpi_nn : ∀ n, 0 ≤ mmcPi c a n := fun n => by
          unfold mmcPi mmcWeight; split_ifs <;> positivity
        have hlim : Tendsto (fun N : ℕ =>
            ∑ n ∈ Finset.range (N + 1), mmcPi c a n * ((min n c : ℝ) * μ)) atTop (nhds lam) := by
          have h1 := ((hasSum_iff_tendsto_nat_of_nonneg hpi_nn 1).mp hsum1).mul_const lam
          rw [one_mul] at h1
          refine h1.congr fun N => ?_
          rw [Finset.sum_range_succ', Finset.sum_mul]
          rw [Nat.cast_zero, min_eq_left (Nat.cast_nonneg c), zero_mul, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hstep := hdb k
          unfold mmcPi
          have : mmcWeight c a (k + 1) / mmcZ c a * ((min (k + 1) c : ℝ) * μ) =
              mmcWeight c a k / mmcZ c a * lam := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hstep]
          push_cast; exact this.symm
        exact (hasSum_iff_tendsto_nat_of_nonneg
          (fun n => mul_nonneg (hpi_nn n) (by positivity)) lam).mpr
          ((tendsto_add_atTop_iff_nat 1).mp hlim)
      have hlit : (erlangC c a * ρ / (1 - ρ) + a) = lam * ((erlangC c a * ρ / (1 - ρ) + a) / lam) ∧
          erlangC c a * ρ / (1 - ρ) = lam * ((erlangC c a * ρ / (1 - ρ)) / lam) :=
        ⟨(mul_div_cancel₀ _ hlam.ne').symm, (mul_div_cancel₀ _ hlam.ne').symm⟩
      exact ⟨hZpos, hsum1, htail, hflux, hlit⟩
    · intro hρ1 ⟨π, hπ0, hdbπ, hsum⟩
      have hge : ∀ k : ℕ, π c ≤ π (c + k) := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          have hstep : π (c + k) ≤ π (c + k + 1) := by
            have := hdbπ (c + k)
            have hmin : min ((↑(c + k) : ℝ) + 1) (c : ℝ) = (c : ℝ) := by
              exact_mod_cast Nat.min_eq_right (by omega : c ≤ c + k + 1)
            rw [hmin] at this
            have hlam_ge : (c : ℝ) * μ ≤ lam := (one_le_div (mul_pos hcpos hμ)).mp hρ1
            nlinarith [hπ0 (c + k), hπ0 (c + k + 1)]
          exact le_trans ih (by simpa [Nat.add_assoc] using hstep)
      have hπc_eq : π c = 0 := by
        by_contra hne
        have hpos : 0 < π c := lt_of_le_of_ne (hπ0 c) (Ne.symm hne)
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_zero_of_hasSum_nonneg hπ0 hsum)) (π c) hpos
        have hlt := hN (c + N) (Nat.le_add_left N c)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hπ0 (c + N))] at hlt
        linarith [hge N]
      have hdown : ∀ k : ℕ, k ≤ c → π (c - k) = 0 := fun k hk => by
        induction k with
        | zero => simpa using hπc_eq
        | succ k ih =>
          have h1 := ih (Nat.le_of_succ_le hk)
          have hsub : c - (k + 1) + 1 = c - k := by omega
          have := hdbπ (c - (k + 1))
          rw [hsub, h1, zero_mul] at this
          exact (mul_eq_zero.mp this).resolve_right hlam.ne'
      have hπ0_eq : π 0 = 0 := by simpa using hdown c (le_refl c)
      have hall0 : ∀ n, π n = 0 := fun n => by
        induction n with
        | zero => exact hπ0_eq
        | succ n ih =>
          have := hdbπ n; rw [ih, zero_mul] at this
          have hminpos : 0 < (min (n + 1) c : ℝ) := by
            exact_mod_cast Nat.lt_min.mpr ⟨Nat.succ_pos n, hc⟩
          exact (mul_eq_zero.mp this.symm).resolve_right (mul_pos hminpos hμ).ne'
      have hzero : HasSum π 0 := by rw [show π = 0 from funext hall0]; exact hasSum_zero
      exact zero_ne_one (hzero.unique hsum)
    · intro path
      induction path with
      | nil =>
        intro s₀ s₁
        simp only [List.reverse_nil, List.nil_append, List.zipWith, List.prod_cons,
          List.prod_nil, mul_one]
        exact hrev s₀ s₁
      | cons mid rest ih =>
        intro s₀ s₁
        have hstep := ih mid s₁
        have hlhs : List.zipWith (mmcRate c lam μ) (s₀ :: mid :: rest) ((mid :: rest) ++ [s₁]) =
            mmcRate c lam μ s₀ mid :: List.zipWith (mmcRate c lam μ) (mid :: rest) (rest ++ [s₁]) := rfl
        have hrhs : List.zipWith (mmcRate c lam μ) (s₁ :: (mid :: rest).reverse)
            ((mid :: rest).reverse ++ [s₀]) =
            List.zipWith (mmcRate c lam μ) (s₁ :: rest.reverse) (rest.reverse ++ [mid]) ++
              [mmcRate c lam μ mid s₀] := by
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
          clear ih hstep hlhs
          have hlen : (s₁ :: rest.reverse).length = (rest.reverse ++ [mid]).length := by simp
          have hzip : ∀ (l₁ l₂ : List ℕ) (x y : ℕ), l₁.length = l₂.length →
              List.zipWith (mmcRate c lam μ) (l₁ ++ [x]) (l₂ ++ [y]) =
                List.zipWith (mmcRate c lam μ) l₁ l₂ ++ [mmcRate c lam μ x y] := by
            intro l₁
            induction l₁ with
            | nil => intro l₂ x y hl; cases l₂ with | nil => rfl | cons _ _ => simp at hl
            | cons a l₁ ihl =>
              intro l₂ x y hl
              cases l₂ with
              | nil => simp at hl
              | cons b l₂ =>
                simp only [List.cons_append, List.zipWith_cons_cons]
                congr 1; exact ihl l₂ x y (by simpa using hl)
          have h1 : (s₁ :: (rest.reverse ++ [mid])) = (s₁ :: rest.reverse) ++ [mid] := rfl
          have h2 : rest.reverse ++ mid :: [s₀] = (rest.reverse ++ [mid]) ++ [s₀] := by simp
          rw [h1, h2]
          exact hzip (s₁ :: rest.reverse) (rest.reverse ++ [mid]) mid s₀ hlen
        rw [hlhs, hrhs, List.prod_cons, List.prod_append, List.prod_singleton]
        calc mmcWeight c a s₀ * (mmcRate c lam μ s₀ mid *
              (List.zipWith (mmcRate c lam μ) (mid :: rest) (rest ++ [s₁])).prod)
            = (mmcWeight c a s₀ * mmcRate c lam μ s₀ mid) *
                (List.zipWith (mmcRate c lam μ) (mid :: rest) (rest ++ [s₁])).prod := by ring
          _ = (mmcWeight c a mid * mmcRate c lam μ mid s₀) *
                (List.zipWith (mmcRate c lam μ) (mid :: rest) (rest ++ [s₁])).prod := by
              rw [hrev s₀ mid]
          _ = mmcRate c lam μ mid s₀ *
                (mmcWeight c a mid *
                  (List.zipWith (mmcRate c lam μ) (mid :: rest) (rest ++ [s₁])).prod) := by ring
          _ = mmcRate c lam μ mid s₀ *
                (mmcWeight c a s₁ *
                  (List.zipWith (mmcRate c lam μ) (s₁ :: rest.reverse) (rest.reverse ++ [mid])).prod) := by
              rw [hstep]
          _ = mmcWeight c a s₁ *
                ((List.zipWith (mmcRate c lam μ) (s₁ :: rest.reverse) (rest.reverse ++ [mid])).prod *
                  mmcRate c lam μ mid s₀) := by ring

/-! ## Section 3: Eigen's Replicator–Mutator Quasispecies Error Threshold -/

/-- Eigen two-class replicator–mutator vector field `x' = x ((Q σ - 1) - (σ - 1) x)`. -/
def eigenField (σ Q x : ℝ) : ℝ :=
  x * ((Q * σ - 1) - (σ - 1) * x)

/-- Maximum maintainable genome length `L_max = log σ / (-log (1 - μ))`. -/
noncomputable def eigenLmax (σ μ : ℝ) : ℝ :=
  Real.log σ / (-Real.log (1 - μ))

/-- Linearized `2×2` Eigen quasispecies matrix `[[Q σ, 0], [(1 - Q) σ, 1]]`. -/
def eigenMat (σ Q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![Q * σ, 0], ![(1 - Q) * σ, 1]]

private lemma hasDerivAt_const_of_zero_deriv {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hderiv : ∀ s ∈ Set.Icc 0 t, HasDerivAt g 0 s) : g t = g 0 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rfl
  · have hcont : ContinuousOn g (Set.Icc 0 t) :=
      fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hpos hcont
      (fun s hs => hderiv s ⟨hs.1.le, hs.2.le⟩)
    have h0 : (g t - g 0) / (t - 0) = 0 := hslope.symm
    have hnum := (div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hpos.ne')
    linarith

private lemma le_of_nonpos_deriv {g g' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hderiv : ∀ s ∈ Set.Icc 0 t, HasDerivAt g (g' s) s)
    (hnp : ∀ s ∈ Set.Icc 0 t, g' s ≤ 0) : g t ≤ g 0 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · exact le_refl _
  · have hcont : ContinuousOn g (Set.Icc 0 t) :=
      fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hpos hcont
      (fun s hs => hderiv s ⟨hs.1.le, hs.2.le⟩)
    have hle : g' c ≤ 0 := hnp c ⟨hc.1.le, hc.2.le⟩
    rw [hslope] at hle
    have hnum : g t - g 0 ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hle (sub_nonneg.mpr ht)
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hpos.ne')] at this
    linarith

/-- **Theorem 3 (Eigen's Replicator–Mutator Error Threshold & Quasispecies Matrix)**:
Exact 3-regime Bernoulli closed-form phase transition at `Q σ = 1`, exact maximum genome length
`L_max = log σ / (-log(1 - μ))` (plus classic `L_max ≤ log σ / μ`), and exact `2×2` quasispecies
eigenvalue/eigenvector crossing. -/
theorem eigen_replicator_mutator_error_threshold {σ μ : ℝ} (hσ : 1 < σ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    (∀ (L : ℕ), let Q := (1 - μ) ^ L
      ((Q * σ > 1 ↔ (L : ℝ) < eigenLmax σ μ) ∧
       (Q * σ ≤ 1 ↔ eigenLmax σ μ ≤ (L : ℝ)))) ∧
    eigenLmax σ μ ≤ Real.log σ / μ ∧
    (∀ (Q : ℝ) (x : ℝ → ℝ) (t : ℝ), 0 < Q → Q ≤ 1 → 0 ≤ t →
      (∀ s ∈ Set.Icc 0 t, HasDerivAt x (eigenField σ Q (x s)) s) →
      (Q * σ < 1 → (∀ s ∈ Set.Icc 0 t, 0 ≤ x s) →
        x t ≤ x 0 * Real.exp ((Q * σ - 1) * t)) ∧
      (Q * σ = 1 → (∀ s ∈ Set.Icc 0 t, 0 < x s) →
        x t = x 0 / (1 + (σ - 1) * x 0 * t)) ∧
      (1 < Q * σ → (∀ s ∈ Set.Icc 0 t, 0 < x s) →
        let xStar := (Q * σ - 1) / (σ - 1)
        xStar ∈ Set.Ioc 0 1 ∧
        x t = xStar / (1 + (xStar / x 0 - 1) * Real.exp (-(Q * σ - 1) * t)))) ∧
    (∀ (Q : ℝ), 1 < Q * σ →
      let xStar := (Q * σ - 1) / (σ - 1)
      HasDerivAt (eigenField σ Q) (Q * σ - 1) 0 ∧
      HasDerivAt (eigenField σ Q) (-(Q * σ - 1)) xStar ∧
      Tendsto (fun t : ℝ => xStar / (1 + (xStar / (1 / 2) - 1) * Real.exp (-(Q * σ - 1) * t)))
        atTop (nhds xStar)) ∧
    (∀ (Q : ℝ), 0 < Q → Q ≤ 1 →
      (eigenMat σ Q).det = Q * σ ∧
      (eigenMat σ Q).trace = Q * σ + 1 ∧
      (∀ lam : ℝ, (Matrix.of ![![Q * σ - lam, 0], ![(1 - Q) * σ, 1 - lam]]).det =
        (Q * σ - lam) * (1 - lam)) ∧
      (eigenMat σ Q).mulVec ![0, 1] = ![0, 1] ∧
      (let xStar := (Q * σ - 1) / (σ - 1)
       (eigenMat σ Q).mulVec ![xStar, 1 - xStar] = (Q * σ) • ![xStar, 1 - xStar])) := by
  have h1μ0 : 0 < 1 - μ := sub_pos.mpr hμ1
  have h1μ1 : 1 - μ < 1 := by linarith
  have hneglog : 0 < -Real.log (1 - μ) := neg_pos.mpr (Real.log_neg h1μ0 h1μ1)
  have hlogσ : 0 < Real.log σ := Real.log_pos hσ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L Q
    have hQpos : 0 < Q := pow_pos h1μ0 L
    have hlog_iff : Q * σ > 1 ↔ (L : ℝ) < eigenLmax σ μ := by
      rw [gt_iff_lt, ← Real.log_pos_iff (mul_pos hQpos (by linarith)).le,
        Real.log_mul hQpos.ne' (by linarith), Real.log_pow]
      unfold eigenLmax
      rw [lt_div_iff₀ hneglog]
      constructor <;> intro h <;> linarith
    exact ⟨hlog_iff, by rw [← not_lt, ← gt_iff_lt, hlog_iff, not_lt]⟩
  · unfold eigenLmax
    have hμle : μ ≤ -Real.log (1 - μ) := by
      have := Real.add_one_le_exp (-μ)
      have hlog := Real.log_le_log h1μ0 (by linarith : 1 - μ ≤ Real.exp (-μ))
      rw [Real.log_exp] at hlog; linarith
    exact div_le_div_of_nonneg_left hlogσ.le hμ0 hμle
  · intro Q x t _ hQ1 ht hode
    refine ⟨?_, ?_, ?_⟩
    · intro hsub hnn
      let g : ℝ → ℝ := fun s => x s * Real.exp (-(Q * σ - 1) * s)
      have hgd : ∀ s ∈ Set.Icc 0 t, HasDerivAt g (-(σ - 1) * (x s) ^ 2 * Real.exp (-(Q * σ - 1) * s)) s := by
        intro s hs
        have hlin : HasDerivAt (fun u => -(Q * σ - 1) * u) (-(Q * σ - 1)) s := by
          simpa using (hasDerivAt_id s).const_mul (-(Q * σ - 1))
        have hexp := (Real.hasDerivAt_exp _).comp s hlin
        exact ((hode s hs).mul hexp).congr_deriv (by
          dsimp only [Function.comp, id, eigenField]; ring)
      have hnp : ∀ s ∈ Set.Icc 0 t, -(σ - 1) * (x s) ^ 2 * Real.exp (-(Q * σ - 1) * s) ≤ 0 :=
        fun s _ => by
          have hex : 0 ≤ Real.exp (-(Q * σ - 1) * s) := (Real.exp_pos _).le
          have hσx : 0 ≤ (σ - 1) * (x s) ^ 2 := mul_nonneg (by linarith) (sq_nonneg (x s))
          have hprod : 0 ≤ (σ - 1) * (x s) ^ 2 * Real.exp (-(Q * σ - 1) * s) := mul_nonneg hσx hex
          linarith
      have hle := le_of_nonpos_deriv ht hgd hnp
      simp only [g, mul_zero, Real.exp_zero, mul_one] at hle
      have hexp_pos := Real.exp_pos ((Q * σ - 1) * t)
      have hinv : Real.exp (-(Q * σ - 1) * t) * Real.exp ((Q * σ - 1) * t) = 1 := by
        rw [← Real.exp_add, show -(Q * σ - 1) * t + (Q * σ - 1) * t = 0 by ring, Real.exp_zero]
      calc x t = x t * (Real.exp (-(Q * σ - 1) * t) * Real.exp ((Q * σ - 1) * t)) := by rw [hinv, mul_one]
        _ = (x t * Real.exp (-(Q * σ - 1) * t)) * Real.exp ((Q * σ - 1) * t) := by ring
        _ ≤ x 0 * Real.exp ((Q * σ - 1) * t) := mul_le_mul_of_nonneg_right hle hexp_pos.le
    · intro hcrit hpos
      let g : ℝ → ℝ := fun s => (x s)⁻¹ - (σ - 1) * s
      have hgd : ∀ s ∈ Set.Icc 0 t, HasDerivAt g 0 s := by
        intro s hs
        have h1 := (hode s hs).inv (hpos s hs).ne'
        have h2 : HasDerivAt (fun u => (σ - 1) * u) (σ - 1) s := by
          simpa using (hasDerivAt_id s).const_mul (σ - 1)
        exact (h1.sub h2).congr_deriv (by
          unfold eigenField; rw [hcrit]; have := (hpos s hs).ne'; field_simp; ring)
      have hconst := hasDerivAt_const_of_zero_deriv ht hgd
      simp only [g, mul_zero, sub_zero] at hconst
      have hx0 : x 0 ≠ 0 := (hpos 0 ⟨le_refl 0, ht⟩).ne'
      have hxt : x t ≠ 0 := (hpos t ⟨ht, le_refl t⟩).ne'
      have hinv : (x t)⁻¹ = (1 + (σ - 1) * x 0 * t) / x 0 := by
        have : (x t)⁻¹ = (x 0)⁻¹ + (σ - 1) * t := by linarith
        rw [this]; field_simp
      have hden : 1 + (σ - 1) * x 0 * t ≠ 0 := by
        have hx0pos := hpos 0 ⟨le_refl 0, ht⟩
        have hterm : 0 ≤ (σ - 1) * x 0 * t := by
          have : 0 ≤ σ - 1 := by linarith
          positivity
        linarith
      rw [← inv_inv (x t), hinv, inv_div]
    · intro hsup hpos
      set xStar := (Q * σ - 1) / (σ - 1)
      have hxS_mem : xStar ∈ Set.Ioc 0 1 :=
        ⟨div_pos (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by nlinarith)⟩
      let r : ℝ := Q * σ - 1
      have hr : 0 < r := by simp [r]; linarith
      let g : ℝ → ℝ := fun s => (xStar / x s - 1) * Real.exp (r * s)
      have hgd : ∀ s ∈ Set.Icc 0 t, HasDerivAt g 0 s := by
        intro s hs
        have hxs : x s ≠ 0 := (hpos s hs).ne'
        have hlin : HasDerivAt (fun u => r * u) r s := by simpa using (hasDerivAt_id s).const_mul r
        have hexp := (Real.hasDerivAt_exp _).comp s hlin
        have h1 : HasDerivAt (fun u => xStar / x u - 1) (-(xStar * eigenField σ Q (x s)) / (x s) ^ 2) s := by
          have := ((hode s hs).inv hxs).const_mul xStar |>.sub_const 1
          exact this.congr_deriv (by ring)
        exact (h1.mul hexp).congr_deriv (by
          dsimp only [Function.comp, id, eigenField]
          have hσ1 : σ - 1 ≠ 0 := by linarith
          simp only [xStar, r]
          field_simp; ring)
      have hconst := hasDerivAt_const_of_zero_deriv ht hgd
      simp only [g, mul_zero, Real.exp_zero, mul_one] at hconst
      have hinv : Real.exp (r * t) * Real.exp (-r * t) = 1 := by
        rw [← Real.exp_add, show r * t + -r * t = 0 by ring, Real.exp_zero]
      have heq : xStar / x t - 1 = (xStar / x 0 - 1) * Real.exp (-r * t) := by
        calc xStar / x t - 1 = ((xStar / x t - 1) * Real.exp (r * t)) * Real.exp (-r * t) := by
              rw [mul_assoc, hinv, mul_one]
          _ = (xStar / x 0 - 1) * Real.exp (-r * t) := by rw [hconst]
      have hxt := (hpos t ⟨ht, le_refl t⟩).ne'
      have hden : 1 + (xStar / x 0 - 1) * Real.exp (-r * t) = xStar / x t := by linarith
      refine ⟨hxS_mem, ?_⟩
      rw [hden]
      have hxS0 : xStar ≠ 0 := hxS_mem.1.ne'
      field_simp
  · intro Q hsup
    set xStar := (Q * σ - 1) / (σ - 1)
    have hfd : ∀ x, HasDerivAt (eigenField σ Q) ((Q * σ - 1) - 2 * (σ - 1) * x) x := fun x => by
      unfold eigenField
      exact ((hasDerivAt_id x).mul ((hasDerivAt_const x (Q * σ - 1)).sub
        ((hasDerivAt_id x).const_mul (σ - 1)))).congr_deriv (by
          dsimp only [Pi.sub_apply, id]; ring)
    have h0 := hfd 0
    have hS := hfd xStar
    have hσ1 : σ - 1 ≠ 0 := by linarith
    refine ⟨by simpa using h0, hS.congr_deriv (by simp [xStar]; field_simp; ring), ?_⟩
    have hexp0 : Tendsto (fun t : ℝ => Real.exp (-(Q * σ - 1) * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    have hden : Tendsto (fun t : ℝ => 1 + (xStar / (1 / 2) - 1) * Real.exp (-(Q * σ - 1) * t))
        atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (hexp0.const_mul (xStar / (1 / 2) - 1))
    simpa using tendsto_const_nhds.div hden one_ne_zero
  · intro Q _ _
    have hσ1 : σ - 1 ≠ 0 := by linarith
    refine ⟨by simp [eigenMat, Matrix.det_fin_two],
      by simp [eigenMat, Matrix.trace, Fin.sum_univ_two],
      fun lam => by simp [Matrix.det_fin_two],
      by ext i; fin_cases i <;> simp [eigenMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      ?_⟩
    ext i; fin_cases i <;>
      simp [eigenMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring

/-! ## Section 4: Parameterized Braess's Paradox & Concrete Witnesses -/

/-- Valid routing flow `(x, y, z)` in the 4-node Braess network (`x: S→A→T`, `y: S→B→T`,
`z: S→A→B→T`). -/
def IsBraessFlow (x y z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 1

/-- Wardrop (Nash) equilibrium with shortcut cost `c ≥ 0`: every used path has minimum latency. -/
def IsBraessWardrop (c x y z : ℝ) : Prop :=
  IsBraessFlow x y z ∧
  let c1 := (x + z) + 1
  let c2 := 1 + (y + z)
  let c3 := (x + z) + c + (y + z)
  (0 < x → c1 ≤ c2 ∧ c1 ≤ c3) ∧
  (0 < y → c2 ≤ c1 ∧ c2 ≤ c3) ∧
  (0 < z → c3 ≤ c1 ∧ c3 ≤ c2)

/-- Social total latency in the Braess network with shortcut cost `c`. -/
def braessTotalLatency (c x y z : ℝ) : ℝ :=
  x * ((x + z) + 1) + y * (1 + (y + z)) + z * ((x + z) + c + (y + z))

/-- **Theorem 4 (Parameterized Braess's Paradox & Concrete D51 Witnesses)**:
1. Exact social optimum: for ALL `c ≥ 0`, `T(x, y, z) - 3/2 = ½(x - y)² + ½ z² + c z ≥ 0`,
   uniquely minimized at `(1/2, 1/2, 0)` (no shortcut used!).
2. Exact pre-shortcut Wardrop equilibrium: uniquely `(1/2, 1/2, 0)` with latency `3/2`.
3. Exact parameterized shortcut phase transition at **`c_crit = 1/2`**:
   - `0 ≤ c < 1/2`: uniquely `(c, c, 1 - 2c)`, latency `2 - c > 3/2`, exact `PoA = 2(2 - c)/3 ∈ (1, 4/3]`.
   - `c ≥ 1/2`: uniquely `(1/2, 1/2, 0)`, latency `3/2`, `PoA = 1`.
4. Concrete witnesses for Galton–Watson (binary `m = 3/2, q* = 1/3`, cubic `m = 2, q* = (√3 - 1)/2`,
   critical `q* = 1`), Poisson (`c = 1/2` vs `c = 2`), `M/M/1` (`ρ = 1/2`), `M/M/2` (`λ = μ = 2`),
   Eigen (`σ = 4, μ = 1/2, L_max = 2`), and Braess (`c = 0, 1/4, 1/2`). -/
theorem braess_paradox_and_d51_witness :
    (∀ (c x y z : ℝ), 0 ≤ c → IsBraessFlow x y z →
      braessTotalLatency c x y z - 3 / 2 = (x - y) ^ 2 / 2 + z ^ 2 / 2 + c * z ∧
      3 / 2 ≤ braessTotalLatency c x y z ∧
      (braessTotalLatency c x y z = 3 / 2 ↔ x = 1 / 2 ∧ y = 1 / 2 ∧ z = 0)) ∧
    (∀ (c : ℝ), 0 ≤ c → c < 1 / 2 →
      (∀ x y z : ℝ, IsBraessWardrop c x y z ↔ x = c ∧ y = c ∧ z = 1 - 2 * c) ∧
      braessTotalLatency c c c (1 - 2 * c) = 2 - c ∧
      3 / 2 < 2 - c ∧
      (2 - c) / (3 / 2) = 2 * (2 - c) / 3 ∧
      1 < 2 * (2 - c) / 3 ∧ 2 * (2 - c) / 3 ≤ 4 / 3) ∧
    (∀ (c : ℝ), 1 / 2 ≤ c →
      (∀ x y z : ℝ, IsBraessWardrop c x y z ↔ x = 1 / 2 ∧ y = 1 / 2 ∧ z = 0) ∧
      braessTotalLatency c (1 / 2) (1 / 2) 0 = 3 / 2) ∧
    (let pBin : Fin 3 → ℝ := ![1 / 4, 0, 3 / 4]
     let pCub : Fin 4 → ℝ := ![1 / 3, 0, 0, 2 / 3]
     let pCrit : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
     IsOffspringPMF pBin ∧ gwMean pBin = 3 / 2 ∧ pgf pBin (1 / 3) = 1 / 3 ∧
     IsOffspringPMF pCub ∧ gwMean pCub = 2 ∧
       pgf pCub ((Real.sqrt 3 - 1) / 2) = (Real.sqrt 3 - 1) / 2 ∧
       (Real.sqrt 3 - 1) / 2 ∈ Set.Ioo 0 1 ∧
     IsOffspringPMF pCrit ∧ gwMean pCrit = 1 ∧ (∀ r ∈ Set.Icc 0 1, pgf pCrit r = r ↔ r = 1) ∧
     poisPgf 2 (1 / 2) < 1 / 2 ∧
     mm1Pi (1 / 2) 0 = 1 / 2 ∧ ((1 / 2 : ℝ) / (1 - 1 / 2) = 1) ∧
       ((1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 = 2) ∧
     mmcZ 2 1 = 3 ∧ erlangC 2 1 = 1 / 3 ∧
     eigenLmax 4 (1 / 2) = 2 ∧
     ((1 - (1 / 2 : ℝ)) ^ 1 * 4 = 2) ∧ ((1 - (1 / 2 : ℝ)) ^ 2 * 4 = 1) ∧
       ((1 - (1 / 2 : ℝ)) ^ 3 * 4 = 1 / 2) ∧
     IsBraessWardrop 0 0 0 1 ∧ braessTotalLatency 0 0 0 1 = 2 ∧
     IsBraessWardrop (1 / 4) (1 / 4) (1 / 4) (1 / 2) ∧
       braessTotalLatency (1 / 4) (1 / 4) (1 / 4) (1 / 2) = 7 / 4 ∧
     IsBraessWardrop (1 / 2) (1 / 2) (1 / 2) 0 ∧
       braessTotalLatency (1 / 2) (1 / 2) (1 / 2) 0 = 3 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c x y z hc ⟨hx, hy, hz, hsum⟩
    have hid : braessTotalLatency c x y z - 3 / 2 = (x - y) ^ 2 / 2 + z ^ 2 / 2 + c * z := by
      unfold braessTotalLatency
      have hxy : x + y = 1 - z := by linarith
      nlinarith
    have hge : 3 / 2 ≤ braessTotalLatency c x y z := by
      nlinarith [sq_nonneg (x - y), sq_nonneg z]
    refine ⟨hid, hge, ?_⟩
    constructor
    · intro heq
      have hz0 : z = 0 := by nlinarith [sq_nonneg (x - y), sq_nonneg z]
      have hxy0 : x - y = 0 := by nlinarith [sq_nonneg z]
      exact ⟨by linarith, by linarith, hz0⟩
    · rintro ⟨rfl, rfl, rfl⟩; unfold braessTotalLatency; norm_num
  · intro c hc0 hc1
    refine ⟨?_, by unfold braessTotalLatency; ring, by linarith, by ring, by linarith, by linarith⟩
    intro x y z
    constructor
    · rintro ⟨⟨hx, hy, hz, hsum⟩, h1, h2, h3⟩
      have hz_pos : 0 < z := by
        by_contra hnz
        have hz0 : z = 0 := le_antisymm (le_of_not_gt hnz) hz
        subst hz0
        by_cases hxc : c < x
        · have := (h1 (lt_of_le_of_lt hc0 hxc)).2; linarith
        · have hyc : c < y := by linarith
          have := (h2 (lt_of_le_of_lt hc0 hyc)).2; linarith
      have ⟨hc31, hc32⟩ := h3 hz_pos
      have hxc : c ≤ x := by linarith
      have hyc : c ≤ y := by linarith
      have hxe : x = c := by
        by_contra hne
        have hgt : c < x := lt_of_le_of_ne hxc (Ne.symm hne)
        have := (h1 (lt_of_le_of_lt hc0 hgt)).2; linarith
      have hye : y = c := by
        by_contra hne
        have hgt : c < y := lt_of_le_of_ne hyc (Ne.symm hne)
        have := (h2 (lt_of_le_of_lt hc0 hgt)).2; linarith
      exact ⟨hxe, hye, by linarith⟩
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨⟨hc0, hc0, by linarith, by ring⟩, ?_, ?_, ?_⟩ <;> intro _ <;> constructor <;> linarith
  · intro c hc
    refine ⟨?_, by unfold braessTotalLatency; norm_num⟩
    intro x y z
    constructor
    · rintro ⟨⟨hx, hy, hz, hsum⟩, h1, h2, h3⟩
      have hz0 : z = 0 := by
        by_contra hne
        have hzpos : 0 < z := lt_of_le_of_ne hz (Ne.symm hne)
        have ⟨hc31, hc32⟩ := h3 hzpos
        linarith
      subst hz0
      have hxe : x = 1 / 2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hypos : 0 < y := by linarith
          have := (h2 hypos).1; linarith
        · have xpos : 0 < x := by linarith
          have := (h1 xpos).1; linarith
      exact ⟨hxe, by linarith, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨⟨by norm_num, by norm_num, le_refl 0, by norm_num⟩, ?_, ?_, ?_⟩ <;> intro _ <;> constructor <;> linarith
  · intro pBin pCub pCrit
    have hsqrt3_gt : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt3_lt : Real.sqrt 3 < 3 := by
      have : (3 : ℝ) = Real.sqrt 9 := by norm_num
      rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hcub : pgf pCub ((Real.sqrt 3 - 1) / 2) = (Real.sqrt 3 - 1) / 2 := by
      unfold pgf
      rw [Fin.sum_univ_four]
      have hp0 : pCub 0 = 1 / 3 := rfl
      have hp1 : pCub 1 = 0 := rfl
      have hp2 : pCub 2 = 0 := rfl
      have hp3 : pCub 3 = 2 / 3 := rfl
      rw [hp0, hp1, hp2, hp3]
      change (1 / 3 : ℝ) * ((Real.sqrt 3 - 1) / 2) ^ 0 +
          0 * ((Real.sqrt 3 - 1) / 2) ^ 1 +
          0 * ((Real.sqrt 3 - 1) / 2) ^ 2 +
          (2 / 3) * ((Real.sqrt 3 - 1) / 2) ^ 3 = (Real.sqrt 3 - 1) / 2
      have h3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq3]
      calc (1 / 3 : ℝ) * ((Real.sqrt 3 - 1) / 2) ^ 0 +
            0 * ((Real.sqrt 3 - 1) / 2) ^ 1 +
            0 * ((Real.sqrt 3 - 1) / 2) ^ 2 +
            (2 / 3) * ((Real.sqrt 3 - 1) / 2) ^ 3
          = (1 / 3) + (1 / 12) * (Real.sqrt 3 ^ 3 - 3 * Real.sqrt 3 ^ 2 + 3 * Real.sqrt 3 - 1) := by ring
        _ = (1 / 3) + (1 / 12) * (3 * Real.sqrt 3 - 3 * 3 + 3 * Real.sqrt 3 - 1) := by rw [h3, hsq3]
        _ = (Real.sqrt 3 - 1) / 2 := by ring
    have hcrit_pmf : IsOffspringPMF pCrit :=
      ⟨fun k => by fin_cases k <;> norm_num [pCrit],
       by rw [Fin.sum_univ_three]; have h0 : pCrit 0 = 1/2 := rfl; have h1 : pCrit 1 = 0 := rfl; have h2 : pCrit 2 = 1/2 := rfl; rw [h0, h1, h2]; norm_num⟩
    have hcrit_m : gwMean pCrit = 1 := by
      unfold gwMean; rw [Fin.sum_univ_three]; have h0 : pCrit 0 = 1/2 := rfl; have h1 : pCrit 1 = 0 := rfl; have h2 : pCrit 2 = 1/2 := rfl; rw [h0, h1, h2]; norm_num
    have hcrit_fix : ∀ r ∈ Set.Icc 0 1, pgf pCrit r = r ↔ r = 1 := by
      intro r _
      unfold pgf
      rw [Fin.sum_univ_three]
      have h0 : pCrit 0 = 1/2 := rfl; have h1 : pCrit 1 = 0 := rfl; have h2 : pCrit 2 = 1/2 := rfl
      rw [h0, h1, h2]
      change (1 / 2 : ℝ) * r ^ 0 + 0 * r ^ 1 + (1 / 2 : ℝ) * r ^ 2 = r ↔ r = 1
      constructor
      · intro h
        have hsq : (r - 1) ^ 2 = 0 := by ring_nf at h ⊢; linarith
        exact eq_of_sub_eq_zero (sq_eq_zero_iff.mp hsq)
      · rintro rfl; norm_num
    have hpois : poisPgf 2 (1 / 2) < 1 / 2 := by
      unfold poisPgf
      have : (2 : ℝ) * (1 / 2 - 1) = -1 := by norm_num
      rw [this, Real.exp_neg]
      have he : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
      exact (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by norm_num; exact he)
    have hmmcz : mmcZ 2 1 = 3 := by
      simp [mmcZ, Finset.sum_range_succ, Nat.factorial]; norm_num
    have herl : erlangC 2 1 = 1 / 3 := by
      rw [erlangC, hmmcz]; norm_num [Nat.factorial]
    have hlmax : eigenLmax 4 (1 / 2) = 2 := by
      unfold eigenLmax
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have hhalf : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
      rw [h4, Real.log_pow, hhalf, Real.log_inv]
      push_cast; field_simp
    refine ⟨⟨fun k => by fin_cases k <;> norm_num [pBin], by simp [Fin.sum_univ_three, pBin]; norm_num⟩,
      by simp [gwMean, Fin.sum_univ_three, pBin]; norm_num,
      by simp [pgf, Fin.sum_univ_three, pBin]; norm_num,
      ⟨fun k => by fin_cases k <;> norm_num [pCub], by simp [Fin.sum_univ_four, pCub]; norm_num⟩,
      by simp [gwMean, Fin.sum_univ_four, pCub]; norm_num,
      hcub, ⟨by linarith, by linarith⟩,
      hcrit_pmf, hcrit_m, hcrit_fix,
      hpois,
      by unfold mm1Pi; norm_num, by norm_num, by norm_num,
      hmmcz, herl,
      hlmax,
      by norm_num, by norm_num, by norm_num,
      by unfold IsBraessWardrop IsBraessFlow; norm_num,
      by unfold braessTotalLatency; norm_num,
      by unfold IsBraessWardrop IsBraessFlow; norm_num,
      by unfold braessTotalLatency; norm_num,
      by unfold IsBraessWardrop IsBraessFlow; norm_num,
      by unfold braessTotalLatency; norm_num⟩

end TheoryLab.NNSubRiemannian.D51
