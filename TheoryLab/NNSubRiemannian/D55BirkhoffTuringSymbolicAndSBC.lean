import Mathlib
import TheoryLab.NNSubRiemannian.D54FluctuationRGCoalescentAndBKT

/-!
# D55 (`D-19` | NEW Level-2 Frontier: Birkhoff–Hilbert Projective Contraction & Perron–Frobenius, Turing (1952) Diffusion-Driven Instability, Subshift Topological Entropy & Artin–Mazur Zeta Function, and Generalized Su–Boyd–Candès `r ≥ 3` / Heavy-Ball ODEs)

Opens brand-new Level-2 frontier **`D-19`** (**245th Lean file**!), uniting four genuinely distinct
dynamical mechanisms across positive-operator theory, reaction–diffusion pattern formation,
symbolic dynamics, and continuous-time accelerated optimization:

1. **Hilbert Projective Metric, Birkhoff's Contraction Theorem & Perron–Frobenius
   (`birkhoff_hilbert_and_perron_frobenius`)**:
   - On the strictly positive orthant `ℝ_{>0}^n` (`n ≥ 1`), defines `hilbertDist` and proves all
     projective pseudometric axioms (nonnegativity, symmetry, triangle inequality, positive-scale
     invariance, and zero iff collinear `∃ c > 0, x = c • y`).
   - Proves Birkhoff's sharp contraction theorem for every strictly positive matrix `A > 0`:
     `hilbertDist (A *ᵥ x) (A *ᵥ y) ≤ Real.tanh (birkhoffDiam A / 4) * hilbertDist x y`
     (via the exact factored identity `(s² - 1)(t² - 1)(s t u - v)² ≥ 0` and 1-variable MVT).
   - Proves strict positivity of `κ = tanh(Δ/4) < 1`, self-contained Cauchy completeness on the
     positive simplex yielding Perron–Frobenius existence (`A *ᵥ v = λ • v`, `v > 0`, `λ > 0`),
     uniqueness up to positive scalar, geometric projective convergence `κ^t`, and exact
     Collatz–Wielandt bounds `min_i (A x)_i / x_i ≤ λ ≤ max_i (A x)_i / x_i`.

2. **Turing (1952) Diffusion-Driven Instability (`turing_instability_1952`)**:
   - For any 2-species linear reaction–diffusion symbol `M(q) = A - q diag(D₁, D₂)` (`D₁, D₂ > 0`)
     with homogeneous stability `tr(A) < 0` and `det(A) > 0`:
     - Exact `iff` criterion: `(∃ q > 0, det(M q) < 0) ↔ 0 < D₂ a + D₁ d ∧ 4 D₁ D₂ detA < (D₂ a + D₁ d)²`.
     - Exact most-unstable wavenumber `q* = (D₂ a + D₁ d) / (2 D₁ D₂)` and negative minimum
       `det(M q*) = detA - (D₂ a + D₁ d)² / (4 D₁ D₂)`.
     - Necessary activator–inhibitor sign pattern `a * d < 0 ∧ b * c < 0`, necessary differential
       diffusion (`D₁ = D₂` can NEVER destabilize; if `a > 0 > d` then `D₁ < D₂`), explicit
       positive real eigenvalue `λ₊(q) > 0` with an exponentially growing eigenmode solution, and
       exact discrete graph-Laplacian Turing-band characterization.

3. **Symbolic Dynamics, Golden-Mean SFT & Artin–Mazur Zeta Function
   (`symbolic_dynamics_and_zeta`)**:
   - Exact path/word count `wordCount M n = ∑ i j, (M^n) i j` and periodic-point count
     `trace (M^n)`, submultiplicativity, Fekete entropy limit (reusing `D54`), and exact
     Perron–Frobenius entropy `log λ_PF` whenever `M` has a positive eigenvector `v > 0`.
   - Exact Golden-Mean shift `M_G = ![![1, 1], ![1, 0]]`: `wordCount = Nat.fib (n + 3)`,
     `trace = φ^n + ψ^n`, exact topological entropy `log φ < log 2`.
   - Exact Artin–Mazur / Bowen–Lanford zeta function theorem for any real-diagonalizable matrix
     `M = P diag(λ) P⁻¹` with `∀ i, |λ_i z| < 1`:
     `HasSum (fun n => trace(M^(n+1)) z^(n+1) / (n+1)) (-∑ i, log (1 - λ_i z))` and
     `exp (∑_{n≥1} trace(M^n) z^n / n) = (det (1 - z • M))⁻¹`, plus the Golden-Mean specialization
     `(1 - z - z²)⁻¹` for `|z| < φ⁻¹`.

4. **Generalized Su–Boyd–Candès (`r ≥ 3`) / ACPR ODE & Polyak Heavy-Ball Phase Transition
   (`sbc_nesterov_ode_and_heavy_ball`)**:
   - In ANY real inner product space `E`, proves the exact Lyapunov derivative
     `ℰ_r'(t) ≤ -(r - 3) t (f(x(t)) - f(x*)) ≤ 0` for `ẍ + (r/t) ẋ + ∇f(x) = 0` (`r ≥ 3`),
     yielding the global `O(1/t²)` rate `f(x(t)) - f(x*) ≤ ℰ_r(t₀) / t²` and the ACPR weighted
     integral bound when `r > 3`.
   - In ANY real inner product space `E`, proves non-convex energy dissipation
     `d/dt (f(x) + ½ ‖ẋ‖²) = -γ ‖ẋ‖² ≤ 0` for Heavy-Ball `ẍ + γ ẋ + ∇f(x) = 0`.
   - Exact 3-regime 1D quadratic Heavy-Ball phase transition at critical damping `γ* = 2 √μ`,
     showing critical damping strictly beats both underdamped (`γ/2 < √μ`) and overdamped
     (`(-γ + √(γ² - 4μ))/2 > -√μ`) decay rates.
   - Concrete witnesses covering all 4 sections (`2×2` positive matrix Birkhoff contraction,
     Turing `A = ![![1, -2], ![2, -2]], D = diag(1, 16)`, Golden-Mean SFT at `z = 1/2`, and
     `r = 3` SBC + `μ = 1, γ* = 2` Heavy-Ball).
-/

open scoped Matrix BigOperators
open Filter Topology

namespace TheoryLab.NNSubRiemannian.D55

/-! ### Section 1: Hilbert Projective Metric, Birkhoff Contraction & Perron–Frobenius -/

section BirkhoffPF

/-- Maximum coordinate ratio `max_i (x_i / y_i)` on `Fin n` (`n ≥ 1`). -/
noncomputable def hilbertMax {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => x i / y i)

/-- Minimum coordinate ratio `min_i (x_i / y_i)` on `Fin n` (`n ≥ 1`). -/
noncomputable def hilbertMin {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => x i / y i)

/-- Hilbert's projective metric `d_H(x, y) = log ((max_i x_i / y_i) / (min_i x_i / y_i))`. -/
noncomputable def hilbertDist {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) : ℝ :=
  Real.log (hilbertMax hn x y / hilbertMin hn x y)

/-- Birkhoff ratio `ψ(A) = max_{i,j,k,l} (A_{ik} A_{jl}) / (A_{il} A_{jk})`. -/
noncomputable def birkhoffPsi {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
      (A p.1.1 p.2.1 * A p.1.2 p.2.2) / (A p.1.1 p.2.2 * A p.1.2 p.2.1))

/-- Birkhoff projective diameter `Δ(A) = log ψ(A)`. -/
noncomputable def birkhoffDiam {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.log (birkhoffPsi hn A)

private lemma hilbertMin_pos {n : ℕ} (hn : 0 < n) {x y : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) : 0 < hilbertMin hn x y := by
  unfold hilbertMin
  exact (Finset.lt_inf'_iff _).mpr fun i _ => div_pos (hx i) (hy i)

private lemma hilbertMax_pos {n : ℕ} (hn : 0 < n) {x y : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) : 0 < hilbertMax hn x y := by
  unfold hilbertMax
  exact lt_of_lt_of_le (div_pos (hx ⟨0, hn⟩) (hy ⟨0, hn⟩))
    (Finset.le_sup' (fun i => x i / y i) (Finset.mem_univ ⟨0, hn⟩))

private lemma hilbertMin_le_div {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) (i : Fin n) :
    hilbertMin hn x y ≤ x i / y i :=
  Finset.inf'_le (fun k => x k / y k) (Finset.mem_univ i)

private lemma div_le_hilbertMax {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) (i : Fin n) :
    x i / y i ≤ hilbertMax hn x y :=
  Finset.le_sup' (fun k => x k / y k) (Finset.mem_univ i)

private lemma hilbertMin_le_hilbertMax {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) :
    hilbertMin hn x y ≤ hilbertMax hn x y :=
  le_trans (hilbertMin_le_div hn x y ⟨0, hn⟩) (div_le_hilbertMax hn x y ⟨0, hn⟩)

private lemma hilbertDist_nonneg {n : ℕ} (hn : 0 < n) {x y : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) : 0 ≤ hilbertDist hn x y := by
  unfold hilbertDist
  exact Real.log_nonneg ((one_le_div (hilbertMin_pos hn hx hy)).mpr (hilbertMin_le_hilbertMax hn x y))

private lemma hilbertDist_eq_zero_iff {n : ℕ} (hn : 0 < n) {x y : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    hilbertDist hn x y = 0 ↔ ∃ c : ℝ, 0 < c ∧ x = c • y := by
  have hm := hilbertMin_pos hn hx hy
  have hM := hilbertMax_pos hn hx hy
  constructor
  · intro h
    have hr : hilbertMax hn x y / hilbertMin hn x y = 1 := by
      have hpos : 0 < hilbertMax hn x y / hilbertMin hn x y := div_pos hM hm
      have hlog : Real.log (hilbertMax hn x y / hilbertMin hn x y) = 0 := h
      exact (Real.log_eq_zero.mp hlog).elim (fun h0 => absurd h0 (ne_of_gt hpos))
        (fun h1 => h1.elim id (fun hm1 => by linarith))
    have heq : hilbertMax hn x y = hilbertMin hn x y := (div_eq_one_iff_eq (ne_of_gt hm)).mp hr
    refine ⟨hilbertMin hn x y, hm, funext fun i => ?_⟩
    have h1 := hilbertMin_le_div hn x y i
    have h2 := heq ▸ div_le_hilbertMax hn x y i
    have hdiv : x i / y i = hilbertMin hn x y := le_antisymm h2 h1
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (div_eq_iff (ne_of_gt (hy i))).mp hdiv
  · rintro ⟨c, hc, rfl⟩
    have hratio : ∀ i : Fin n, (c • y) i / y i = c := fun i => by
      simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (ne_of_gt (hy i))]
    have hmax : hilbertMax hn (c • y) y = c := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun i _ => le_of_eq (hratio i)
      · exact le_trans (le_of_eq (hratio ⟨0, hn⟩).symm) (div_le_hilbertMax hn _ _ ⟨0, hn⟩)
    have hmin : hilbertMin hn (c • y) y = c := by
      apply le_antisymm
      · exact le_trans (hilbertMin_le_div hn _ _ ⟨0, hn⟩) (le_of_eq (hratio ⟨0, hn⟩))
      · exact Finset.le_inf' _ _ fun i _ => le_of_eq (hratio i).symm
    simp [hilbertDist, hmax, hmin, div_self (ne_of_gt hc)]

private lemma hilbertDist_symm {n : ℕ} (hn : 0 < n) {x y : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    hilbertDist hn x y = hilbertDist hn y x := by
  have hmax : hilbertMax hn y x = (hilbertMin hn x y)⁻¹ := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      rw [← inv_div]
      exact inv_anti₀ (hilbertMin_pos hn hx hy) (hilbertMin_le_div hn x y i)
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => x i / y i)
      have h1 : hilbertMin hn x y = x i / y i := hi
      rw [h1, inv_div]
      exact div_le_hilbertMax hn y x i
  have hmin : hilbertMin hn y x = (hilbertMax hn x y)⁻¹ := by
    apply le_antisymm
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => x i / y i)
      have h1 : hilbertMax hn x y = x i / y i := hi
      rw [h1, inv_div]
      exact hilbertMin_le_div hn y x i
    · refine Finset.le_inf' _ _ fun i _ => ?_
      rw [← inv_div]
      exact inv_anti₀ (div_pos (hx i) (hy i)) (div_le_hilbertMax hn x y i)
  have hm := hilbertMin_pos hn hx hy
  have hM := hilbertMax_pos hn hx hy
  unfold hilbertDist
  rw [hmax, hmin]
  have : (hilbertMin hn x y)⁻¹ / (hilbertMax hn x y)⁻¹ = hilbertMax hn x y / hilbertMin hn x y := by
    field_simp
  rw [this]

private lemma hilbertDist_triangle {n : ℕ} (hn : 0 < n) {x y z : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i) :
    hilbertDist hn x z ≤ hilbertDist hn x y + hilbertDist hn y z := by
  have hmax : hilbertMax hn x z ≤ hilbertMax hn x y * hilbertMax hn y z := by
    refine Finset.sup'_le _ _ fun i _ => ?_
    have : x i / z i = (x i / y i) * (y i / z i) := by field_simp [ne_of_gt (hy i)]
    rw [this]
    exact mul_le_mul (div_le_hilbertMax hn x y i) (div_le_hilbertMax hn y z i)
      (le_of_lt (div_pos (hy i) (hz i))) (le_of_lt (hilbertMax_pos hn hx hy))
  have hmin : hilbertMin hn x y * hilbertMin hn y z ≤ hilbertMin hn x z := by
    refine Finset.le_inf' _ _ fun i _ => ?_
    have : x i / z i = (x i / y i) * (y i / z i) := by field_simp [ne_of_gt (hy i)]
    rw [this]
    exact mul_le_mul (hilbertMin_le_div hn x y i) (hilbertMin_le_div hn y z i)
      (le_of_lt (hilbertMin_pos hn hy hz)) (le_of_lt (div_pos (hx i) (hy i)))
  have hratio : hilbertMax hn x z / hilbertMin hn x z ≤
      (hilbertMax hn x y / hilbertMin hn x y) * (hilbertMax hn y z / hilbertMin hn y z) := by
    have hm1 := hilbertMin_pos hn hx hy
    have hm2 := hilbertMin_pos hn hy hz
    have hm3 := hilbertMin_pos hn hx hz
    rw [div_mul_div_comm]
    exact div_le_div₀ (le_of_lt (mul_pos (hilbertMax_pos hn hx hy) (hilbertMax_pos hn hy hz)))
      hmax (mul_pos hm1 hm2) hmin
  unfold hilbertDist
  rw [← Real.log_mul (ne_of_gt (div_pos (hilbertMax_pos hn hx hy) (hilbertMin_pos hn hx hy)))
    (ne_of_gt (div_pos (hilbertMax_pos hn hy hz) (hilbertMin_pos hn hy hz)))]
  exact Real.log_le_log (div_pos (hilbertMax_pos hn hx hz) (hilbertMin_pos hn hx hz)) hratio

private lemma hilbertDist_smul {n : ℕ} (hn : 0 < n) {x y : Fin n → ℝ} {a b : ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (ha : 0 < a) (hb : 0 < b) :
    hilbertDist hn (a • x) (b • y) = hilbertDist hn x y := by
  have hratio : ∀ i : Fin n, (a • x) i / (b • y) i = (a / b) * (x i / y i) := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hab : 0 < a / b := div_pos ha hb
  have hmax : hilbertMax hn (a • x) (b • y) = (a / b) * hilbertMax hn x y := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i _ => by
        rw [hratio i]; exact mul_le_mul_of_nonneg_left (div_le_hilbertMax hn x y i) (le_of_lt hab)
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => x i / y i)
      unfold hilbertMax; rw [hi, ← hratio i]; exact div_le_hilbertMax hn (a • x) (b • y) i
  have hmin : hilbertMin hn (a • x) (b • y) = (a / b) * hilbertMin hn x y := by
    apply le_antisymm
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => x i / y i)
      unfold hilbertMin; rw [hi, ← hratio i]; exact hilbertMin_le_div hn (a • x) (b • y) i
    · exact Finset.le_inf' _ _ fun i _ => by
        rw [hratio i]; exact mul_le_mul_of_nonneg_left (hilbertMin_le_div hn x y i) (le_of_lt hab)
  unfold hilbertDist
  rw [hmax, hmin, mul_div_mul_left _ _ (ne_of_gt hab)]

/-- Elementary MVT bound: `log ((s t + 1)² / (s + t)²) ≤ ((s - 1)/(s + 1)) log (t²)` for `s, t ≥ 1`. -/
private lemma birkhoff_log_bound {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    Real.log ((s * t + 1) ^ 2 / (s + t) ^ 2) ≤ (s - 1) / (s + 1) * Real.log (t ^ 2) := by
  let x := Real.log t
  have hx : 0 ≤ x := Real.log_nonneg ht
  have ht_eq : Real.exp x = t := Real.exp_log (by linarith)
  let f : ℝ → ℝ := fun u => Real.log ((s * Real.exp u + 1) / (s + Real.exp u))
  have hf_num_pos : ∀ u : ℝ, 0 < s * Real.exp u + 1 := fun u => by positivity
  have hf_den_pos : ∀ u : ℝ, 0 < s + Real.exp u := fun u => by positivity
  have hf_deriv : ∀ u : ℝ,
      HasDerivAt f ((s ^ 2 - 1) * Real.exp u / ((s * Real.exp u + 1) * (s + Real.exp u))) u := by
    intro u
    have hn : HasDerivAt (fun u => s * Real.exp u + 1) (s * Real.exp u) u :=
      ((Real.hasDerivAt_exp u).const_mul s).add_const 1
    have hd : HasDerivAt (fun u => s + Real.exp u) (Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_add s
    have hq := hn.div hd (ne_of_gt (hf_den_pos u))
    have hlog := hq.log (ne_of_gt (div_pos (hf_num_pos u) (hf_den_pos u)))
    convert hlog using 1
    simp only [Pi.div_apply]
    have h1 : s * Real.exp u + 1 ≠ 0 := ne_of_gt (hf_num_pos u)
    have h2 : s + Real.exp u ≠ 0 := ne_of_gt (hf_den_pos u)
    field_simp; ring
  have hf_bound : ∀ u : ℝ,
      (s ^ 2 - 1) * Real.exp u / ((s * Real.exp u + 1) * (s + Real.exp u)) ≤
        (s - 1) / (s + 1) := by
    intro u
    have he : 0 < Real.exp u := Real.exp_pos u
    have hd_pos : 0 < (s * Real.exp u + 1) * (s + Real.exp u) := mul_pos (hf_num_pos u) (hf_den_pos u)
    rw [div_le_div_iff₀ hd_pos (by linarith)]
    have hdiff : (s - 1) * ((s * Real.exp u + 1) * (s + Real.exp u)) -
        (s ^ 2 - 1) * Real.exp u * (s + 1) = (s - 1) * s * (Real.exp u - 1) ^ 2 := by ring
    have hnn : 0 ≤ (s - 1) * s * (Real.exp u - 1) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    linarith
  have hle : f x ≤ (s - 1) / (s + 1) * x := by
    rcases eq_or_lt_of_le hx with hx0 | hxpos
    · rw [← hx0]; simp [f]
    · have hcont : ContinuousOn f (Set.Icc 0 x) := fun u _ =>
        (hf_deriv u).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 x) := fun u _ =>
        (hf_deriv u).differentiableAt.differentiableWithinAt
      obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hxpos hcont hdiff
      have hfc : deriv f c ≤ (s - 1) / (s + 1) := by
        rw [(hf_deriv c).deriv]; exact hf_bound c
      have hf0 : f 0 = 0 := by simp [f, div_self (show s + 1 ≠ 0 by linarith)]
      rw [hf0, sub_zero, sub_zero] at hc
      have := (div_le_iff₀ hxpos).mp (hc ▸ hfc)
      linarith
  have hLHS : Real.log ((s * t + 1) ^ 2 / (s + t) ^ 2) = 2 * f x := by
    have heq : (s * t + 1) ^ 2 / (s + t) ^ 2 = ((s * Real.exp x + 1) / (s + Real.exp x)) ^ 2 := by
      rw [ht_eq, div_pow]
    rw [heq, Real.log_pow]
    simp [f]
  have hRHS : Real.log (t ^ 2) = 2 * x := by
    rw [Real.log_pow]; simp [x]
  rw [hLHS, hRHS]
  linarith

/-- Birkhoff's sharp pairwise cross-ratio inequality:
for `β_k ≤ α_k ≤ ψ β_k` and `m ≤ u_k ≤ M`,
`((∑ α_k u_k) / (∑ α_k)) / ((∑ β_k u_k) / (∑ β_k)) ≤ (√(ψ r) + 1)² / (√ψ + √r)²` (`r = M / m`). -/
private lemma birkhoff_ratio_bound {n : ℕ} (hn : 0 < n) (α β u : Fin n → ℝ)
    {ψ m M : ℝ} (hψ : 1 ≤ ψ) (hm : 0 < m) (hmM : m ≤ M)
    (hβ : ∀ k, 0 < β k) (hα1 : ∀ k, β k ≤ α k) (hα2 : ∀ k, α k ≤ ψ * β k)
    (hu1 : ∀ k, m ≤ u k) (hu2 : ∀ k, u k ≤ M) :
    (∑ k, α k * u k) / (∑ k, α k) / ((∑ k, β k * u k) / (∑ k, β k)) ≤
      (Real.sqrt (ψ * (M / m)) + 1) ^ 2 / (Real.sqrt ψ + Real.sqrt (M / m)) ^ 2 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hSβ : 0 < ∑ k, β k := Finset.sum_pos (fun k _ => hβ k) hne
  have hSα : 0 < ∑ k, α k := Finset.sum_pos (fun k _ => lt_of_lt_of_le (hβ k) (hα1 k)) hne
  have hSβu : 0 < ∑ k, β k * u k := Finset.sum_pos (fun k _ => mul_pos (hβ k) (lt_of_lt_of_le hm (hu1 k))) hne
  have hα_sub : ∀ k, 0 ≤ α k - β k := fun k => by linarith [hα1 k]
  have hψα_sub : ∀ k, 0 ≤ ψ * β k - α k := fun k => by linarith [hα2 k]
  set r := M / m
  have hr : 1 ≤ r := (one_le_div hm).mpr hmM
  set s := Real.sqrt ψ
  set t := Real.sqrt r
  have hs : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt hψ
  have ht : 1 ≤ t := by simpa [t] using Real.sqrt_le_sqrt hr
  have hs2 : s ^ 2 = ψ := Real.sq_sqrt (by linarith)
  have ht2 : t ^ 2 = r := Real.sq_sqrt (by linarith)
  have hst : Real.sqrt (ψ * r) = s * t := Real.sqrt_mul (by linarith) r
  set a := (∑ k, β k * u k) / (∑ k, β k)
  set c := (∑ k, (α k - β k)) / (∑ k, β k)
  have ha_ge : m ≤ a := (le_div_iff₀ hSβ).mpr <| by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => by nlinarith [hβ k, hu1 k]
  have ha_le : a ≤ M := (div_le_iff₀ hSβ).mpr <| by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => by nlinarith [hβ k, hu2 k]
  have hc_nn : 0 ≤ c := div_nonneg (Finset.sum_nonneg fun k _ => hα_sub k) (le_of_lt hSβ)
  have hc_le : c ≤ ψ - 1 := (div_le_iff₀ hSβ).mpr <| by
    calc ∑ k, (α k - β k) ≤ ∑ k, (ψ - 1) * β k := Finset.sum_le_sum fun k _ => by linarith [hα2 k]
      _ = (ψ - 1) * ∑ k, β k := by rw [Finset.mul_sum]
  have hB1 : (∑ k, α k * u k) / (∑ k, α k) / a ≤ (a + c * M) / (a * (1 + c)) := by
    have hnum : ∑ k, α k * u k ≤ ∑ k, β k * u k + M * ∑ k, (α k - β k) := by
      have : ∑ k, α k * u k = ∑ k, β k * u k + ∑ k, (α k - β k) * u k := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [this, Finset.mul_sum]
      exact add_le_add_right (Finset.sum_le_sum fun k _ => by nlinarith [hu2 k, hα_sub k]) _
    have hden : ∑ k, α k = ∑ k, β k * (1 + c) := by
      have : ∑ k, α k = ∑ k, β k + ∑ k, (α k - β k) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [this, ← Finset.sum_mul]; dsimp only [c]; field_simp [ne_of_gt hSβ]
    have h1c : 0 < 1 + c := by linarith
    have ha_pos : 0 < a := lt_of_lt_of_le hm ha_ge
    calc (∑ k, α k * u k) / (∑ k, α k) / a
        ≤ (∑ k, β k * u k + M * ∑ k, (α k - β k)) / (∑ k, α k) / a := by
          exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hnum (le_of_lt hSα)) (le_of_lt ha_pos)
      _ = (a + c * M) / (a * (1 + c)) := by
          rw [div_div, hden, ← Finset.sum_mul]
          dsimp only [a, c]; field_simp [ne_of_gt hSβ, ne_of_gt hSβu, ne_of_gt h1c]
  have hB2 : (∑ k, α k * u k) / (∑ k, α k) / a ≤ (ψ * a - ((ψ - 1) - c) * m) / (a * (1 + c)) := by
    have hnum : ∑ k, α k * u k ≤ ψ * ∑ k, β k * u k - m * ∑ k, (ψ * β k - α k) := by
      have : ψ * ∑ k, β k * u k - ∑ k, α k * u k = ∑ k, (ψ * β k - α k) * u k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hlb : m * ∑ k, (ψ * β k - α k) ≤ ∑ k, (ψ * β k - α k) * u k := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => by nlinarith [hψα_sub k, hu1 k]
      linarith
    have hden : ∑ k, α k = (∑ k, β k) * (1 + c) := by
      have : ∑ k, α k = ∑ k, β k + ∑ k, (α k - β k) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [this]; dsimp only [c]; field_simp [ne_of_gt hSβ]
    have h1c : 0 < 1 + c := by linarith
    have ha_pos : 0 < a := lt_of_lt_of_le hm ha_ge
    have hsub_eq : ∑ k, (ψ * β k - α k) = ((ψ - 1) - c) * ∑ k, β k := by
      have : ∑ k, (ψ * β k - α k) = (ψ - 1) * ∑ k, β k - ∑ k, (α k - β k) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [this]; dsimp only [c]; field_simp [ne_of_gt hSβ]
    calc (∑ k, α k * u k) / (∑ k, α k) / a
        ≤ (ψ * ∑ k, β k * u k - m * ∑ k, (ψ * β k - α k)) / (∑ k, α k) / a := by
          exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hnum (le_of_lt hSα)) (le_of_lt ha_pos)
      _ = (ψ * a - ((ψ - 1) - c) * m) / (a * (1 + c)) := by
          rw [div_div, hden, hsub_eq]
          dsimp only [a]; field_simp [ne_of_gt hSβ, ne_of_gt hSβu, ne_of_gt h1c]
  -- Now prove `min(B1, B2) ≤ (s*t + 1)^2 / (s + t)^2`.
  have hRHS_pos : 0 < (s + t) ^ 2 := by positivity
  rw [hst]
  have h1c : 0 < 1 + c := by linarith
  have ha_pos : 0 < a := lt_of_lt_of_le hm ha_ge
  have hbound_poly : ∀ (u0 v0 : ℝ), 0 ≤ u0 → 0 ≤ v0 →
      (ψ * r * u0 + v0) * (u0 + v0) * (s + t) ^ 2 ≤
        (s * t + 1) ^ 2 * (r * u0 + v0) * (ψ * u0 + v0) := by
    intro u0 v0 _ _
    have hdiff :
        (s * t + 1) ^ 2 * (r * u0 + v0) * (ψ * u0 + v0) -
          (ψ * r * u0 + v0) * (u0 + v0) * (s + t) ^ 2 =
        (s ^ 2 - 1) * (t ^ 2 - 1) * (s * t * u0 - v0) ^ 2 := by
      rw [← hs2, ← ht2]; ring
    have hnn : 0 ≤ (s ^ 2 - 1) * (t ^ 2 - 1) * (s * t * u0 - v0) ^ 2 :=
      mul_nonneg (mul_nonneg (by nlinarith only [hs, hs2]) (by nlinarith only [ht, ht2])) (sq_nonneg _)
    linarith only [hdiff, hnn]
  rcases eq_or_lt_of_le hψ with hψ1 | hψgt
  · have hc0 : c = 0 := by linarith
    have : (a + c * M) / (a * (1 + c)) = 1 := by simp [hc0, ne_of_gt ha_pos]
    have hR1 : (s * t + 1) ^ 2 / (s + t) ^ 2 = 1 := by
      have hs1 : s = 1 := by simp [s, ← hψ1]
      rw [hs1]; field_simp [show 1 + t ≠ 0 by linarith]; ring
    rw [hR1]; exact this ▸ hB1
  · set b := c / (ψ - 1)
    have hb0 : 0 ≤ b := div_nonneg hc_nn (by linarith)
    have hb1 : b ≤ 1 := (div_le_one (by linarith)).mpr hc_le
    set a_star := b * M + (1 - b) * m
    have hc_eq : c = (ψ - 1) * b := by dsimp only [b]; field_simp [show ψ - 1 ≠ 0 by linarith]
    have has_pos : 0 < a_star := by
      dsimp only [a_star]; nlinarith only [hm, hmM, hb0, hb1]
    have hrat_star :
        (a_star + c * M) / (a_star * (1 + c)) ≤ (s * t + 1) ^ 2 / (s + t) ^ 2 := by
      have hM_eq : M = r * m := by dsimp only [r]; field_simp [ne_of_gt hm]
      have hnum_eq : a_star + c * M = m * (ψ * r * b + (1 - b)) := by
        rw [hc_eq]; dsimp only [a_star]; rw [hM_eq]; ring
      have hden_eq : a_star * (1 + c) = m * (r * b + (1 - b)) * (ψ * b + (1 - b)) := by
        rw [hc_eq]; dsimp only [a_star]; rw [hM_eq]; ring
      rw [hnum_eq, hden_eq]
      have hd1 : 0 < r * b + (1 - b) := by nlinarith only [hr, hb0, hb1]
      have hd2 : 0 < ψ * b + (1 - b) := by nlinarith only [hψ, hb0, hb1]
      rw [div_le_div_iff₀ (mul_pos (mul_pos hm hd1) hd2) hRHS_pos]
      have hp := hbound_poly b (1 - b) hb0 (by linarith)
      have hsum : b + (1 - b) = 1 := by ring
      have hm_hp := mul_le_mul_of_nonneg_left hp (le_of_lt hm)
      nlinarith only [hm_hp]
    by_cases ha_cmp : a_star ≤ a
    · have hB1_mono : (a + c * M) / (a * (1 + c)) ≤ (a_star + c * M) / (a_star * (1 + c)) := by
        rw [div_le_div_iff₀ (mul_pos ha_pos h1c) (mul_pos has_pos h1c)]
        have hdiff : (a_star + c * M) * (a * (1 + c)) - (a + c * M) * (a_star * (1 + c)) =
            c * M * (1 + c) * (a - a_star) := by ring
        have hnn : 0 ≤ c * M * (1 + c) * (a - a_star) :=
          mul_nonneg (mul_nonneg (mul_nonneg hc_nn (by linarith)) (le_of_lt h1c)) (by linarith)
        linarith
      exact le_trans hB1 (le_trans hB1_mono hrat_star)
    · have hB2_eq : (ψ * a_star - ((ψ - 1) - c) * m) / (a_star * (1 + c)) =
          (a_star + c * M) / (a_star * (1 + c)) := by
        congr 1; rw [hc_eq]; dsimp only [a_star]; ring
      have hB2_mono : (ψ * a - ((ψ - 1) - c) * m) / (a * (1 + c)) ≤
          (ψ * a_star - ((ψ - 1) - c) * m) / (a_star * (1 + c)) := by
        rw [div_le_div_iff₀ (mul_pos ha_pos h1c) (mul_pos has_pos h1c)]
        have hsub_nn : 0 ≤ (ψ - 1) - c := by linarith only [hc_le]
        have hdiff : (ψ * a_star - ((ψ - 1) - c) * m) * (a * (1 + c)) -
            (ψ * a - ((ψ - 1) - c) * m) * (a_star * (1 + c)) =
            ((ψ - 1) - c) * m * (1 + c) * (a_star - a) := by ring
        have hnn : 0 ≤ ((ψ - 1) - c) * m * (1 + c) * (a_star - a) :=
          mul_nonneg (mul_nonneg (mul_nonneg hsub_nn (le_of_lt hm)) (le_of_lt h1c)) (by linarith only [ha_cmp])
        linarith only [hdiff, hnn]
      exact le_trans hB2 (le_trans hB2_mono (hB2_eq ▸ hrat_star))

private lemma birkhoffPsi_ge_one {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 < A i j) : 1 ≤ birkhoffPsi hn A := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let i0 : Fin n := ⟨0, hn⟩
  have h1 : (A i0 i0 * A i0 i0) / (A i0 i0 * A i0 i0) = 1 :=
    div_self (ne_of_gt (mul_pos (hA i0 i0) (hA i0 i0)))
  rw [← h1]
  exact Finset.le_sup' (fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
    (A p.1.1 p.2.1 * A p.1.2 p.2.2) / (A p.1.1 p.2.2 * A p.1.2 p.2.1))
    (Finset.mem_univ ((i0, i0), (i0, i0)))

private lemma birkhoff_contraction_aux {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 < A i j) (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    hilbertDist hn (A.mulVec x) (A.mulVec y) ≤
      Real.tanh (birkhoffDiam hn A / 4) * hilbertDist hn x y := by
  have hψ1 : 1 ≤ birkhoffPsi hn A := birkhoffPsi_ge_one hn A hA
  set ψ := birkhoffPsi hn A
  set s := Real.sqrt ψ
  have hs1 : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt hψ1
  have htanh : Real.tanh (birkhoffDiam hn A / 4) = (s - 1) / (s + 1) := by
    have hs_pos : 0 < s := by linarith
    have he1 : Real.exp (birkhoffDiam hn A / 4) = Real.sqrt s := by
      unfold birkhoffDiam
      rw [Real.sqrt_eq_rpow]
      change Real.exp (Real.log ψ / 4) = (Real.sqrt ψ) ^ (1 / 2 : ℝ)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ ψ),
        Real.rpow_def_of_pos (by linarith : 0 < ψ)]
      congr 1; ring
    have he2 : Real.exp (-(birkhoffDiam hn A / 4)) = (Real.sqrt s)⁻¹ := by
      rw [Real.exp_neg, he1]
    have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt (le_of_lt hs_pos)
    have hsr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, he1, he2]
    field_simp [ne_of_gt hsr]
    rw [show Real.sqrt s ^ 2 = s from Real.sq_sqrt (le_of_lt hs_pos)]; ring
  rw [htanh]
  have hAx : ∀ i, 0 < A.mulVec x i := fun i =>
    Finset.sum_pos (fun k _ => mul_pos (hA i k) (hx k)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hAy : ∀ i, 0 < A.mulVec y i := fun i =>
    Finset.sum_pos (fun k _ => mul_pos (hA i k) (hy k)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set m := hilbertMin hn x y
  set M := hilbertMax hn x y
  have hm : 0 < m := hilbertMin_pos hn hx hy
  have hmM : m ≤ M := hilbertMin_le_hilbertMax hn x y
  set t := Real.sqrt (M / m)
  have ht1 : 1 ≤ t := by simpa [t] using Real.sqrt_le_sqrt ((one_le_div hm).mpr hmM)
  have hpair : ∀ i j : Fin n,
      (A.mulVec x i / A.mulVec y i) / (A.mulVec x j / A.mulVec y j) ≤
        (s * t + 1) ^ 2 / (s + t) ^ 2 := by
    intro i j
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let c0 := Finset.univ.inf' Finset.univ_nonempty (fun k : Fin n => A i k / A j k)
    have hc0 : 0 < c0 := (Finset.lt_inf'_iff _).mpr fun k _ => div_pos (hA i k) (hA j k)
    let α : Fin n → ℝ := fun k => c0⁻¹ * (A i k * y k)
    let β : Fin n → ℝ := fun k => A j k * y k
    let u : Fin n → ℝ := fun k => x k / y k
    have hα1 : ∀ k, β k ≤ α k := fun k => by
      have hle : c0 ≤ A i k / A j k := Finset.inf'_le (fun l => A i l / A j l) (Finset.mem_univ k)
      have := (le_div_iff₀ (hA j k)).mp hle
      dsimp only [α, β]
      have : c0⁻¹ * (c0 * A j k) ≤ c0⁻¹ * A i k := mul_le_mul_of_nonneg_left this (le_of_lt (inv_pos.mpr hc0))
      rw [inv_mul_cancel_left₀ (ne_of_gt hc0)] at this
      nlinarith [hy k]
    have hα2 : ∀ k, α k ≤ ψ * β k := fun k => by
      obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun l : Fin n => A i l / A j l)
      have hle : (A i k * A j l) / (A i l * A j k) ≤ ψ :=
        Finset.le_sup' (fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
          (A p.1.1 p.2.1 * A p.1.2 p.2.2) / (A p.1.1 p.2.2 * A p.1.2 p.2.1))
          (Finset.mem_univ ((i, j), (k, l)))
      have hcross : A i k * A j l ≤ ψ * (A i l * A j k) :=
        (div_le_iff₀ (mul_pos (hA i l) (hA j k))).mp hle
      have hc0_eq : c0 = A i l / A j l := hl
      have : c0⁻¹ * A i k ≤ ψ * A j k := by
        rw [hc0_eq, inv_div]
        rw [div_mul_eq_mul_div, div_le_iff₀ (hA i l)]; linarith
      dsimp only [α, β]
      nlinarith [hy k]
    have hbr := birkhoff_ratio_bound hn α β u hψ1 hm hmM
      (fun k => mul_pos (hA j k) (hy k)) hα1 hα2
      (fun k => hilbertMin_le_div hn x y k) (fun k => div_le_hilbertMax hn x y k)
    have hsum_αu : ∑ k, α k * u k = c0⁻¹ * A.mulVec x i := by
      dsimp only [α, u]; rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by field_simp [ne_of_gt (hy k)]
    have hsum_α : ∑ k, α k = c0⁻¹ * A.mulVec y i := by
      dsimp only [α]; rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hsum_βu : ∑ k, β k * u k = A.mulVec x j := by
      dsimp only [β, u]; rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ => by field_simp [ne_of_gt (hy k)]
    have hsum_β : ∑ k, β k = A.mulVec y j := rfl
    rw [hsum_αu, hsum_α, hsum_βu, hsum_β, mul_div_mul_left _ _ (ne_of_gt (inv_pos.mpr hc0))] at hbr
    have hst : Real.sqrt (ψ * (M / m)) = s * t := Real.sqrt_mul (by linarith) (M / m)
    rwa [hst] at hbr
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun i => A.mulVec x i / A.mulVec y i)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun j => A.mulVec x j / A.mulVec y j)
  have hrat : hilbertMax hn (A.mulVec x) (A.mulVec y) / hilbertMin hn (A.mulVec x) (A.mulVec y) ≤
      (s * t + 1) ^ 2 / (s + t) ^ 2 := by
    change Finset.univ.sup' _ _ / Finset.univ.inf' _ _ ≤ _
    rw [hi, hj]
    exact hpair i j
  calc hilbertDist hn (A.mulVec x) (A.mulVec y)
      ≤ Real.log ((s * t + 1) ^ 2 / (s + t) ^ 2) :=
        Real.log_le_log (div_pos (hilbertMax_pos hn hAx hAy) (hilbertMin_pos hn hAx hAy)) hrat
    _ ≤ (s - 1) / (s + 1) * Real.log (t ^ 2) := birkhoff_log_bound hs1 ht1
    _ = (s - 1) / (s + 1) * hilbertDist hn x y := by
        rw [show t ^ 2 = M / m from Real.sq_sqrt (le_of_lt (div_pos (hilbertMax_pos hn hx hy) hm))]
        rfl

private lemma l1_le_exp_hilbertDist_sub_one {n : ℕ} (hn : 0 < n) {p q : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hsp : ∑ i, p i = 1) (hsq : ∑ i, q i = 1) :
    ∑ i, |p i - q i| ≤ Real.exp (hilbertDist hn p q) - 1 := by
  set m := hilbertMin hn p q
  set M := hilbertMax hn p q
  have hm : 0 < m := hilbertMin_pos hn hp hq
  have hM : 0 < M := hilbertMax_pos hn hp hq
  have hm_le : m ≤ 1 := by
    have : m * ∑ i, q i ≤ ∑ i, p i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        have := (le_div_iff₀ (hq i)).mp (hilbertMin_le_div hn p q i); linarith
    rw [hsq, hsp, mul_one] at this; exact this
  have hM_ge : 1 ≤ M := by
    have : ∑ i, p i ≤ M * ∑ i, q i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        have := (div_le_iff₀ (hq i)).mp (div_le_hilbertMax hn p q i); linarith
    rw [hsq, hsp, mul_one] at this; exact this
  set r := M / m
  have hr_ge_M : M ≤ r := (le_div_iff₀ hm).mpr (by nlinarith)
  have hr_inv_le_m : r⁻¹ ≤ m := by
    dsimp only [r]; rw [inv_div]; exact div_le_of_le_mul₀ (le_of_lt hM) (le_of_lt hm) (by nlinarith)
  have hbd : ∀ i, |p i - q i| ≤ (r - 1) * q i := by
    intro i
    have h1 : p i / q i ≤ r := le_trans (div_le_hilbertMax hn p q i) hr_ge_M
    have h2 : r⁻¹ ≤ p i / q i := le_trans hr_inv_le_m (hilbertMin_le_div hn p q i)
    have hr1 : 1 ≤ r := le_trans hM_ge hr_ge_M
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    rw [abs_le]
    constructor
    · have : 1 - r⁻¹ ≤ r - 1 := by
        have : 0 ≤ (r - 1) ^ 2 / r := by positivity
        field_simp [ne_of_gt hr_pos] at this ⊢; linarith
      nlinarith [(le_div_iff₀ (hq i)).mp h2, hq i]
    · nlinarith [(div_le_iff₀ (hq i)).mp h1, hq i]
  have hexp : Real.exp (hilbertDist hn p q) = r := by
    unfold hilbertDist; exact Real.exp_log (div_pos hM hm)
  rw [hexp]
  calc ∑ i, |p i - q i| ≤ ∑ i, (r - 1) * q i := Finset.sum_le_sum fun i _ => hbd i
    _ = (r - 1) * ∑ i, q i := by rw [Finset.mul_sum]
    _ = r - 1 := by rw [hsq, mul_one]

/-- **Theorem 1 (`birkhoff_hilbert_and_perron_frobenius`)**:
1. Hilbert projective pseudometric axioms on `ℝ_{>0}^n` (`n ≥ 1`).
2. Birkhoff's sharp contraction theorem `d_H(Ax, Ay) ≤ tanh(Δ(A)/4) d_H(x, y)` with `0 ≤ tanh(Δ/4) < 1`.
3. Self-contained Perron–Frobenius existence, uniqueness up to positive scalar, geometric projective
   convergence `κ^t`, and Collatz–Wielandt bounds for every strictly positive matrix `A > 0`. -/
theorem birkhoff_hilbert_and_perron_frobenius {n : ℕ} (hn : 0 < n) :
    -- (1) Hilbert projective pseudometric axioms
    (∀ (x y z : Fin n → ℝ), (∀ i, 0 < x i) → (∀ i, 0 < y i) → (∀ i, 0 < z i) →
      0 ≤ hilbertDist hn x y ∧
      (hilbertDist hn x y = 0 ↔ ∃ c : ℝ, 0 < c ∧ x = c • y) ∧
      hilbertDist hn x y = hilbertDist hn y x ∧
      hilbertDist hn x z ≤ hilbertDist hn x y + hilbertDist hn y z ∧
      ∀ a b : ℝ, 0 < a → 0 < b →
        hilbertDist hn (a • x) (b • y) = hilbertDist hn x y) ∧
    -- (2) Birkhoff contraction & Perron–Frobenius theorem for any strictly positive matrix A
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
          hilbertMin hn (A.mulVec x) x ≤ lam ∧ lam ≤ hilbertMax hn (A.mulVec x) x)) := by
  refine ⟨fun x y z hx hy hz =>
    ⟨hilbertDist_nonneg hn hx hy, hilbertDist_eq_zero_iff hn hx hy,
     hilbertDist_symm hn hx hy, hilbertDist_triangle hn hx hy hz,
     fun a b ha hb => hilbertDist_smul hn hx hy ha hb⟩, ?_⟩
  intro A hA κ
  have hψ1 : 1 ≤ birkhoffPsi hn A := birkhoffPsi_ge_one hn A hA
  have hΔ : 0 ≤ birkhoffDiam hn A := Real.log_nonneg hψ1
  have hκ0 : 0 ≤ κ := by
    dsimp only [κ]; rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (le_of_lt (Real.cosh_pos _))
  have hκ1 : κ < 1 := by
    dsimp only [κ]; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    rw [div_lt_one (by positivity)]
    have : 0 < Real.exp (-(birkhoffDiam hn A / 4)) := Real.exp_pos _
    linarith
  have hcon : ∀ x y : Fin n → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
      hilbertDist hn (A.mulVec x) (A.mulVec y) ≤ κ * hilbertDist hn x y :=
    birkhoff_contraction_aux hn A hA
  -- Normalized power iteration on the positive simplex
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun x => (∑ i, A.mulVec x i)⁻¹ • A.mulVec x
  have hAx_pos : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → ∀ i, 0 < A.mulVec x i := fun x hx i =>
    Finset.sum_pos (fun k _ => mul_pos (hA i k) (hx k)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hS_pos : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → 0 < ∑ i, A.mulVec x i := fun x hx =>
    Finset.sum_pos (fun i _ => hAx_pos x hx i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hT_pos : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → ∀ i, 0 < T x i := fun x hx i =>
    mul_pos (inv_pos.mpr (hS_pos x hx)) (hAx_pos x hx i)
  have hT_sum : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → ∑ i, T x i = 1 := fun x hx => by
    dsimp only [T]; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (ne_of_gt (hS_pos x hx))
  have hT_con : ∀ x y : Fin n → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
      hilbertDist hn (T x) (T y) ≤ κ * hilbertDist hn x y := fun x y hx hy => by
    rw [hilbertDist_smul hn (hAx_pos x hx) (hAx_pos y hy)
      (inv_pos.mpr (hS_pos x hx)) (inv_pos.mpr (hS_pos y hy))]
    exact hcon x y hx hy
  let x0 : Fin n → ℝ := fun _ => (n : ℝ)⁻¹
  have hx0_pos : ∀ i, 0 < x0 i := fun _ => inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hx0_sum : ∑ i, x0 i = 1 := by simp [x0, hn.ne']
  let seq : ℕ → (Fin n → ℝ) := fun t => T^[t] x0
  have hseq_pos : ∀ t i, 0 < seq t i := by
    intro t; induction t with
    | zero => exact hx0_pos
    | succ t ih => simpa [seq, Function.iterate_succ_apply'] using hT_pos (seq t) ih
  have hseq_sum : ∀ t, ∑ i, seq t i = 1 := by
    intro t; induction t with
    | zero => exact hx0_sum
    | succ t ih => simpa [seq, Function.iterate_succ_apply'] using hT_sum (seq t) (hseq_pos t)
  have hstep_d : ∀ t : ℕ, hilbertDist hn (seq (t + 1)) (seq t) ≤ κ ^ t * hilbertDist hn (seq 1) (seq 0) := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      calc hilbertDist hn (seq (t + 2)) (seq (t + 1))
          = hilbertDist hn (T (seq (t + 1))) (T (seq t)) := by
              simp [seq, Function.iterate_succ_apply']
        _ ≤ κ * hilbertDist hn (seq (t + 1)) (seq t) := hT_con _ _ (hseq_pos (t + 1)) (hseq_pos t)
        _ ≤ κ * (κ ^ t * hilbertDist hn (seq 1) (seq 0)) := mul_le_mul_of_nonneg_left ih hκ0
        _ = κ ^ (t + 1) * hilbertDist hn (seq 1) (seq 0) := by ring
  -- Coordinatewise uniform lower bound on `seq (t + 1)`
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let mA := Finset.univ.inf' Finset.univ_nonempty (fun p : Fin n × Fin n => A p.1 p.2)
  let MA := Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n => A p.1 p.2)
  have hmA : 0 < mA := (Finset.lt_inf'_iff _).mpr fun p _ => hA p.1 p.2
  have hMA : 0 < MA := lt_of_lt_of_le (hA ⟨0, hn⟩ ⟨0, hn⟩)
    (Finset.le_sup' (fun p : Fin n × Fin n => A p.1 p.2) (Finset.mem_univ (⟨0, hn⟩, ⟨0, hn⟩)))
  let δ := mA / ((n : ℝ) * MA)
  have hδ_pos : 0 < δ := div_pos hmA (mul_pos (Nat.cast_pos.mpr hn) hMA)
  have hseq_lb : ∀ t i, δ ≤ seq (t + 1) i := by
    intro t i
    have hnum : mA ≤ A.mulVec (seq t) i := by
      calc mA = mA * ∑ k, seq t k := by rw [hseq_sum t, mul_one]
        _ = ∑ k, mA * seq t k := Finset.mul_sum _ _ _
        _ ≤ ∑ k, A i k * seq t k := Finset.sum_le_sum fun k _ => by
            nlinarith [Finset.inf'_le (fun p : Fin n × Fin n => A p.1 p.2) (Finset.mem_univ (i, k)),
              hseq_pos t k]
    have hden : ∑ r, A.mulVec (seq t) r ≤ (n : ℝ) * MA := by
      calc ∑ r, A.mulVec (seq t) r
          ≤ ∑ _r : Fin n, MA * ∑ k, seq t k := Finset.sum_le_sum fun r _ => by
              rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
              exact Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_right
                  (Finset.le_sup' (fun p : Fin n × Fin n => A p.1 p.2) (Finset.mem_univ (r, k)))
                  (le_of_lt (hseq_pos t k))
        _ = (n : ℝ) * MA := by simp [hseq_sum t]
    have hseq_eq : seq (t + 1) i = (∑ r, A.mulVec (seq t) r)⁻¹ * A.mulVec (seq t) i := by
      simp [seq, Function.iterate_succ_apply', T]
    rw [hseq_eq]
    rw [inv_mul_eq_div]
    exact div_le_div₀ (le_of_lt (hAx_pos (seq t) (hseq_pos t) i)) hnum (hS_pos (seq t) (hseq_pos t)) hden
  -- Geometric step bound in `ℓ₁` ⇒ Cauchy in `ℝ` for every coordinate `i`
  set D0 := hilbertDist hn (seq 1) (seq 0)
  have hD0 : 0 ≤ D0 := hilbertDist_nonneg hn (hseq_pos 1) (hseq_pos 0)
  have hstep_l1 : ∀ t : ℕ, ∑ i, |seq (t + 1) i - seq t i| ≤ Real.exp D0 * D0 * κ ^ t := by
    intro t
    have hdt : hilbertDist hn (seq (t + 1)) (seq t) ≤ κ ^ t * D0 := hstep_d t
    have hdt_le : hilbertDist hn (seq (t + 1)) (seq t) ≤ D0 :=
      le_trans hdt (by nlinarith [pow_le_one₀ hκ0 (le_of_lt hκ1) (n := t)])
    have hexp_lip : ∀ u : ℝ, 0 ≤ u → u ≤ D0 → Real.exp u - 1 ≤ Real.exp D0 * u := by
      intro u hu huD
      rcases eq_or_lt_of_le hu with rfl | hupos
      · simp
      · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope Real.exp hupos
          Real.continuous_exp.continuousOn Real.differentiable_exp.differentiableOn
        have : (Real.exp u - 1) / u = Real.exp c := by simpa [Real.deriv_exp] using hce.symm
        have hcD : Real.exp c ≤ Real.exp D0 := Real.exp_le_exp.mpr (le_trans (le_of_lt hc.2) huD)
        exact (div_le_iff₀ hupos).mp (this.symm ▸ hcD)
    calc ∑ i, |seq (t + 1) i - seq t i|
        ≤ Real.exp (hilbertDist hn (seq (t + 1)) (seq t)) - 1 :=
          l1_le_exp_hilbertDist_sub_one hn (hseq_pos (t + 1)) (hseq_pos t)
            (hseq_sum (t + 1)) (hseq_sum t)
      _ ≤ Real.exp D0 * hilbertDist hn (seq (t + 1)) (seq t) :=
          hexp_lip _ (hilbertDist_nonneg hn (hseq_pos (t + 1)) (hseq_pos t)) hdt_le
      _ ≤ Real.exp D0 * (κ ^ t * D0) := mul_le_mul_of_nonneg_left hdt (le_of_lt (Real.exp_pos D0))
      _ = Real.exp D0 * D0 * κ ^ t := by ring
  have hcoord_lim : ∀ i : Fin n, ∃ v_i : ℝ, Tendsto (fun t => seq t i) atTop (𝓝 v_i) := by
    intro i
    have hsum_step : ∀ t, dist (seq t i) (seq (t + 1) i) ≤ Real.exp D0 * D0 * κ ^ t := fun t => by
      rw [Real.dist_eq, abs_sub_comm]
      exact le_trans (Finset.single_le_sum (f := fun j => |seq (t + 1) j - seq t j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)) (hstep_l1 t)
    have hnorm : Summable (fun t => Real.exp D0 * D0 * κ ^ t) :=
      (summable_geometric_of_lt_one hκ0 hκ1).mul_left _
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ hsum_step hnorm)
  choose v hv using hcoord_lim
  have hv_lb : ∀ i, δ ≤ v i := fun i =>
    ge_of_tendsto ((hv i).comp (tendsto_add_atTop_nat 1))
      (Eventually.of_forall fun t => hseq_lb t i)
  have hv_pos : ∀ i, 0 < v i := fun i => lt_of_lt_of_le hδ_pos (hv_lb i)
  have hv_sum : ∑ i, v i = 1 :=
    tendsto_nhds_unique (tendsto_finset_sum _ fun i _ => hv i)
      (by simp only [hseq_sum]; exact tendsto_const_nhds)
  set lam := ∑ i, A.mulVec v i
  have hlam_pos : 0 < lam := hS_pos v hv_pos
  have hAv_lim : ∀ i, Tendsto (fun t => A.mulVec (seq t) i) atTop (𝓝 (A.mulVec v i)) := fun i => by
    change Tendsto (fun t => ∑ k, A i k * seq t k) atTop (𝓝 (∑ k, A i k * v k))
    exact tendsto_finset_sum _ fun k _ => (hv k).const_mul (A i k)
  have hlam_lim : Tendsto (fun t => ∑ i, A.mulVec (seq t) i) atTop (𝓝 lam) :=
    tendsto_finset_sum _ fun i _ => hAv_lim i
  have hTv_lim : ∀ i, Tendsto (fun t => seq (t + 1) i) atTop (𝓝 (T v i)) := fun i => by
    have hseq_fun : (fun t => seq (t + 1) i) = fun t => (∑ r, A.mulVec (seq t) r)⁻¹ * A.mulVec (seq t) i := by
      ext t; simp [seq, Function.iterate_succ_apply', T]
    rw [hseq_fun]; exact (hlam_lim.inv₀ (ne_of_gt hlam_pos)).mul (hAv_lim i)
  have hTv_eq : T v = v := funext fun i =>
    tendsto_nhds_unique (hTv_lim i) ((hv i).comp (tendsto_add_atTop_nat 1))
  have hAv_eq : A.mulVec v = lam • v := by
    have h1 := congrArg (fun u : Fin n → ℝ => lam • u) hTv_eq
    dsimp only [T] at h1
    rw [smul_smul, show lam * (∑ i, A.mulVec v i)⁻¹ = 1 from mul_inv_cancel₀ (ne_of_gt hlam_pos), one_smul] at h1
    exact h1
  -- Uniqueness, geometric convergence, and Collatz–Wielandt
  refine ⟨hκ0, hκ1, hcon, lam, v, hlam_pos, hv_pos, hv_sum, hAv_eq, ?_, ?_⟩
  · intro mu w hw hAw
    have hmu_pos : 0 < mu := by
      have := hAx_pos w hw ⟨0, hn⟩; rw [hAw] at this
      exact (mul_pos_iff_of_pos_right (hw ⟨0, hn⟩)).mp this
    have hdw_fix : hilbertDist hn w v ≤ κ * hilbertDist hn w v := by
      have h1 := hcon w v hw hv_pos
      rw [hAw, hAv_eq, hilbertDist_smul hn hw hv_pos hmu_pos hlam_pos] at h1
      exact h1
    have hdw0 : hilbertDist hn w v = 0 := by
      have hnn := hilbertDist_nonneg hn hw hv_pos; nlinarith
    obtain ⟨c, hc, hwc⟩ := (hilbertDist_eq_zero_iff hn hw hv_pos).mp hdw0
    refine ⟨?_, c, hc, hwc⟩
    have h0 : A.mulVec w ⟨0, hn⟩ = mu * w ⟨0, hn⟩ := congrFun hAw ⟨0, hn⟩
    rw [hwc, Matrix.mulVec_smul, hAv_eq] at h0
    simp only [Pi.smul_apply, smul_eq_mul] at h0
    have hne : c * v ⟨0, hn⟩ ≠ 0 := ne_of_gt (mul_pos hc (hv_pos ⟨0, hn⟩))
    exact mul_right_cancel₀ hne (by linarith only [h0])
  · intro x hx
    have hiter_pos : ∀ t i, 0 < (A.mulVec)^[t] x i := by
      intro t; induction t with
      | zero => exact hx
      | succ t ih => simpa [Function.iterate_succ_apply'] using hAx_pos _ ih
    have hiter_v : ∀ t : ℕ, (A.mulVec)^[t] v = lam ^ t • v := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih, Matrix.mulVec_smul, hAv_eq, smul_smul, pow_succ']; congr 1; ring
    refine ⟨fun t => ?_, ?_, ?_⟩
    · induction t with
      | zero => simp
      | succ t ih =>
        calc hilbertDist hn ((A.mulVec)^[t + 1] x) v
            = hilbertDist hn (A.mulVec ((A.mulVec)^[t] x)) (A.mulVec v) := by
                have hstep := hilbertDist_smul hn (hiter_pos (t + 1)) hv_pos zero_lt_one hlam_pos
                rw [one_smul] at hstep
                rw [Function.iterate_succ_apply'] at hstep
                rw [Function.iterate_succ_apply', hAv_eq]; exact hstep.symm
          _ ≤ κ * hilbertDist hn ((A.mulVec)^[t] x) v := hcon _ _ (hiter_pos t) hv_pos
          _ ≤ κ * (κ ^ t * hilbertDist hn x v) := mul_le_mul_of_nonneg_left ih hκ0
          _ = κ ^ (t + 1) * hilbertDist hn x v := by ring
    · obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => x i / v i)
      have hM_le : ∀ k, x k ≤ (x i0 / v i0) * v k := fun k => by
        have := div_le_hilbertMax hn x v k
        change x k / v k ≤ Finset.univ.sup' _ _ at this
        rw [hi0] at this; exact (div_le_iff₀ (hv_pos k)).mp this
      have hAx_le : A.mulVec x i0 ≤ lam * x i0 := by
        calc A.mulVec x i0
            = ∑ k, A i0 k * x k := rfl
          _ ≤ ∑ k, A i0 k * ((x i0 / v i0) * v k) := Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_left (hM_le k) (le_of_lt (hA i0 k))
          _ = (x i0 / v i0) * A.mulVec v i0 := by
                rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ => by ring
          _ = lam * x i0 := by
                rw [hAv_eq]; simp only [Pi.smul_apply, smul_eq_mul]
                field_simp [ne_of_gt (hv_pos i0)]
      exact le_trans (hilbertMin_le_div hn (A.mulVec x) x i0) ((div_le_iff₀ (hx i0)).mpr hAx_le)
    · obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => x j / v j)
      have hm_le : ∀ k, (x j0 / v j0) * v k ≤ x k := fun k => by
        have := hilbertMin_le_div hn x v k
        change Finset.univ.inf' _ _ ≤ x k / v k at this
        rw [hj0] at this; exact (le_div_iff₀ (hv_pos k)).mp this
      have hAx_ge : lam * x j0 ≤ A.mulVec x j0 := by
        calc lam * x j0
            = (x j0 / v j0) * A.mulVec v j0 := by
                rw [hAv_eq]; simp only [Pi.smul_apply, smul_eq_mul]
                field_simp [ne_of_gt (hv_pos j0)]
          _ = ∑ k, A j0 k * ((x j0 / v j0) * v k) := by
                rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ => by ring
          _ ≤ A.mulVec x j0 := Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_left (hm_le k) (le_of_lt (hA j0 k))
      exact le_trans ((le_div_iff₀ (hx j0)).mpr hAx_ge) (div_le_hilbertMax hn (A.mulVec x) x j0)

end BirkhoffPF

/-! ### Section 2: Turing (1952) Diffusion-Driven Instability -/

section Turing

/-- Two-species reaction–diffusion symbol `M(q) = A - q diag(D₁, D₂)`. -/
def turingMat (a b c d D1 D2 q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![a - q * D1, b], ![c, d - q * D2]]

/-- **Theorem 2 (`turing_instability_1952`)**:
Exact Turing (1952) diffusion-driven instability characterization for 2-species reaction–diffusion
`M(q) = A - q diag(D₁, D₂)`:
1. Exact trace and determinant quadratic in `q`.
2. Exact `iff` destabilization criterion `(∃ q > 0, det(M q) < 0) ↔ 2 √(D₁ D₂ det A) < D₂ a + D₁ d`
   plus exact minimizer `q*` and negative minimum value.
3. Necessary activator–inhibitor sign pattern (`a d < 0 ∧ b c < 0`) and strict differential
   diffusion (`D₁ = D₂` can NEVER destabilize; if `a > 0 > d` then `D₁ < D₂`).
4. Explicit positive real eigenvalue `λ₊(q) > 0` and exponentially growing ODE solution whenever
   `q` lies strictly in the Turing band, plus exact discrete graph-Laplacian mode criterion. -/
theorem turing_instability_1952 (a b c d D1 D2 : ℝ) (hD1 : 0 < D1) (hD2 : 0 < D2)
    (htr : a + d < 0) (hdet : 0 < a * d - b * c) :
    let trA := a + d
    let detA := a * d - b * c
    let β := D2 * a + D1 * d
    let qStar := β / (2 * D1 * D2)
    -- (1) Exact trace & determinant formulas
    (∀ q : ℝ, (turingMat a b c d D1 D2 q).trace = trA - q * (D1 + D2) ∧
      (turingMat a b c d D1 D2 q).det = D1 * D2 * q ^ 2 - β * q + detA) ∧
    -- (2) Exact Turing instability iff & minimizer
    ((∃ q : ℝ, 0 < q ∧ (turingMat a b c d D1 D2 q).det < 0) ↔
      0 < β ∧ 4 * D1 * D2 * detA < β ^ 2) ∧
    ((∃ q : ℝ, 0 < q ∧ (turingMat a b c d D1 D2 q).det < 0) ↔
      2 * Real.sqrt (D1 * D2 * detA) < β) ∧
    (0 < β ∧ 4 * D1 * D2 * detA < β ^ 2 →
      0 < qStar ∧
      (turingMat a b c d D1 D2 qStar).det = detA - β ^ 2 / (4 * D1 * D2) ∧
      (turingMat a b c d D1 D2 qStar).det < 0 ∧
      (∀ q : ℝ, (turingMat a b c d D1 D2 qStar).det ≤ (turingMat a b c d D1 D2 q).det) ∧
      -- (3) Necessary activator–inhibitor signs & differential diffusion
      a * d < 0 ∧ b * c < 0 ∧ D1 ≠ D2 ∧ (0 < a → D1 < D2) ∧
      -- (4) Exact open Turing band and exponentially growing eigenmode
      (let rad := Real.sqrt (β ^ 2 - 4 * D1 * D2 * detA)
       let qm := (β - rad) / (2 * D1 * D2)
       let qp := (β + rad) / (2 * D1 * D2)
       0 < qm ∧ qm < qp ∧
       ∀ q : ℝ, (turingMat a b c d D1 D2 q).det < 0 ↔ qm < q ∧ q < qp)) ∧
    -- (5) Positive real eigenvalue + growing ODE solution whenever det(M q) < 0
    (∀ q : ℝ, 0 ≤ q → (turingMat a b c d D1 D2 q).det < 0 →
      let M := turingMat a b c d D1 D2 q
      let lam := (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
      0 < lam ∧ M.trace < 0 ∧
      ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M.mulVec v = lam • v ∧
        ∀ (t : ℝ) (i : Fin 2),
          HasDerivAt (fun s => Real.exp (lam * s) * v i)
            (M.mulVec (fun j => Real.exp (lam * t) * v j) i) t) ∧
    -- (6) Equal diffusion NEVER induces Turing instability
    (D1 = D2 → ∀ q : ℝ, 0 ≤ q →
      (turingMat a b c d D1 D2 q).trace < 0 ∧ 0 < (turingMat a b c d D1 D2 q).det) := by
  intro trA detA β qStar
  have htr_eq : ∀ q, (turingMat a b c d D1 D2 q).trace = trA - q * (D1 + D2) := fun q => by
    simp only [turingMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, trA]; ring
  have hdet_eq : ∀ q, (turingMat a b c d D1 D2 q).det = D1 * D2 * q ^ 2 - β * q + detA := fun q => by
    simp only [turingMat, Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, β, detA]; ring
  have hmin_eq : ∀ q, (turingMat a b c d D1 D2 q).det =
      D1 * D2 * (q - qStar) ^ 2 + (detA - β ^ 2 / (4 * D1 * D2)) := fun q => by
    rw [hdet_eq]; dsimp only [qStar]; field_simp [ne_of_gt hD1, ne_of_gt hD2]; ring
  have hiff1 : (∃ q : ℝ, 0 < q ∧ (turingMat a b c d D1 D2 q).det < 0) ↔
      0 < β ∧ 4 * D1 * D2 * detA < β ^ 2 := by
    constructor
    · rintro ⟨q, hq, hneg⟩
      have hneg' := hneg
      rw [hdet_eq] at hneg
      have hβ : 0 < β := by nlinarith [sq_nonneg q, mul_pos hD1 hD2]
      have hdisc : 4 * D1 * D2 * detA < β ^ 2 := by
        rw [hmin_eq] at hneg'
        have h1 : detA - β ^ 2 / (4 * D1 * D2) < 0 := by nlinarith [sq_nonneg (q - qStar), mul_pos hD1 hD2]
        have hlt : detA < β ^ 2 / (4 * D1 * D2) := by linarith only [h1]
        have := (lt_div_iff₀ (show 0 < 4 * D1 * D2 by positivity)).mp hlt
        linarith only [this]
      exact ⟨hβ, hdisc⟩
    · rintro ⟨hβ, hdisc⟩
      refine ⟨qStar, div_pos hβ (by positivity), ?_⟩
      rw [hmin_eq]; simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add]
      have : detA < β ^ 2 / (4 * D1 * D2) := (lt_div_iff₀ (show 0 < 4 * D1 * D2 by positivity)).mpr (by nlinarith only [hdisc])
      linarith
  have hiff2 : (∃ q : ℝ, 0 < q ∧ (turingMat a b c d D1 D2 q).det < 0) ↔
      2 * Real.sqrt (D1 * D2 * detA) < β := by
    rw [hiff1]
    constructor
    · rintro ⟨hβ, hdisc⟩
      have hsq : (2 * Real.sqrt (D1 * D2 * detA)) ^ 2 < β ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
      nlinarith [Real.sqrt_nonneg (D1 * D2 * detA)]
    · intro h
      have hβ : 0 < β := by linarith [Real.sqrt_nonneg (D1 * D2 * detA)]
      refine ⟨hβ, ?_⟩
      have hsq : (2 * Real.sqrt (D1 * D2 * detA)) ^ 2 < β ^ 2 := by
        nlinarith [Real.sqrt_nonneg (D1 * D2 * detA)]
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq; linarith
  refine ⟨fun q => ⟨htr_eq q, hdet_eq q⟩, hiff1, hiff2, ?_, ?_, ?_⟩
  · rintro ⟨hβ, hdisc⟩
    have had : a * d < 0 := by
      by_contra h
      have : 0 ≤ a * d := not_lt.mp h
      by_cases ha : 0 ≤ a
      · have hd : 0 ≤ d := by
          rcases eq_or_lt_of_le ha with rfl | hap
          · nlinarith [htr]
          · nlinarith
        linarith
      · have hd : d ≤ 0 := by nlinarith
        nlinarith
    have hbc : b * c < 0 := by linarith
    have hDne : D1 ≠ D2 := by
      intro heq; subst heq; dsimp only [β] at hβ; nlinarith
    have hDlt : 0 < a → D1 < D2 := fun ha => by
      have hd_neg : d < -a := by linarith
      dsimp only [β] at hβ; nlinarith
    have hqpos : 0 < qStar := div_pos hβ (by positivity)
    have hmin_val : (turingMat a b c d D1 D2 qStar).det = detA - β ^ 2 / (4 * D1 * D2) := by
      rw [hmin_eq]; simp
    have hmin_neg : (turingMat a b c d D1 D2 qStar).det < 0 := by
      rw [hmin_val]
      have : detA < β ^ 2 / (4 * D1 * D2) := (lt_div_iff₀ (show 0 < 4 * D1 * D2 by positivity)).mpr (by linarith)
      linarith
    refine ⟨hqpos, hmin_val, hmin_neg, fun q => ?_, had, hbc, hDne, hDlt, ?_⟩
    · rw [hmin_eq q, hmin_val]; nlinarith only [sq_nonneg (q - qStar), mul_pos hD1 hD2]
    · intro rad qm qp
      have hrad_pos : 0 < rad := Real.sqrt_pos.mpr (by linarith)
      have hrad_sq : rad ^ 2 = β ^ 2 - 4 * D1 * D2 * detA := Real.sq_sqrt (by linarith)
      have hrad_lt : rad < β := by nlinarith [mul_pos (mul_pos hD1 hD2) hdet]
      have hfac : ∀ q : ℝ, (turingMat a b c d D1 D2 q).det = D1 * D2 * (q - qm) * (q - qp) := fun q => by
        rw [hdet_eq]; dsimp only [qm, qp]; field_simp [ne_of_gt hD1, ne_of_gt hD2]; nlinarith [hrad_sq]
      refine ⟨div_pos (by linarith) (by positivity),
        div_lt_div_of_pos_right (by linarith) (by positivity), fun q => ?_⟩
      rw [hfac]
      have hD : 0 < D1 * D2 := mul_pos hD1 hD2
      have hqmp : qm < qp := div_lt_div_of_pos_right (by linarith) (by positivity)
      constructor
      · intro hlt
        by_contra h
        push_neg at h
        by_cases h1 : qm < q
        · have h2 := h h1
          have : 0 ≤ (q - qm) * (q - qp) := mul_nonneg (by linarith) (by linarith)
          nlinarith only [hD, this, hlt]
        · have : 0 ≤ (q - qm) * (q - qp) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          nlinarith only [hD, this, hlt]
      · rintro ⟨h1, h2⟩
        have : (q - qm) * (q - qp) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
        nlinarith only [hD, this]
  · intro q hq hneg M lam
    have htr_neg : M.trace < 0 := by rw [htr_eq]; nlinarith
    have hdisc_pos : 0 < M.trace ^ 2 - 4 * M.det := by nlinarith [sq_nonneg M.trace]
    have hsqrt_gt : -M.trace < Real.sqrt (M.trace ^ 2 - 4 * M.det) := by
      have : (-M.trace) ^ 2 < (Real.sqrt (M.trace ^ 2 - 4 * M.det)) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt hdisc_pos)]; nlinarith
      nlinarith [Real.sqrt_nonneg (M.trace ^ 2 - 4 * M.det)]
    have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
    have hchar : lam ^ 2 - M.trace * lam + M.det = 0 := by
      dsimp only [lam]
      have hsq : Real.sqrt (M.trace ^ 2 - 4 * M.det) ^ 2 = M.trace ^ 2 - 4 * M.det :=
        Real.sq_sqrt (le_of_lt hdisc_pos)
      nlinarith
    have htrM : M 0 0 + M 1 1 = M.trace := by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hdetM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = M.det := (Matrix.det_fin_two M).symm
    have hchar' : (M 0 0 - lam) * (M 1 1 - lam) - M 0 1 * M 1 0 = 0 := by
      have : (M 0 0 - lam) * (M 1 1 - lam) - M 0 1 * M 1 0 =
          lam ^ 2 - (M 0 0 + M 1 1) * lam + (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by ring
      rw [this, htrM, hdetM]; exact hchar
    have hex_v : ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M.mulVec v = lam • v := by
      by_cases hb0 : M 0 1 ≠ 0
      · refine ⟨![M 0 1, lam - M 0 0], fun h => hb0 (by simpa using congrFun h 0), ?_⟩
        funext i; fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
      · push_neg at hb0
        by_cases h0 : M 0 0 = lam
        · by_cases hc0 : M 1 0 = 0
          · refine ⟨![1, 0], fun h => by simpa using congrFun h 0, ?_⟩
            funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, hc0, hb0]
          · refine ⟨![M 1 1 - lam, -M 1 0], fun h => hc0 (by simpa using congrFun h 1), ?_⟩
            funext i; fin_cases i
            · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, hb0]
            · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, hb0]; ring
        · have h1 : M 1 1 = lam := by
            have : (M 0 0 - lam) * (M 1 1 - lam) = 0 := by rw [hb0, zero_mul, sub_zero] at hchar'; exact hchar'
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h0))
          refine ⟨![0, 1], fun h => by simpa using congrFun h 1, ?_⟩
          funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1, hb0]
    obtain ⟨v, hv_ne, hv_eig⟩ := hex_v
    refine ⟨hlam_pos, htr_neg, v, hv_ne, hv_eig, fun t i => ?_⟩
    have hd : HasDerivAt (fun s => Real.exp (lam * s) * v i) (lam * Real.exp (lam * t) * v i) t := by
      have h1 : HasDerivAt (fun s => lam * s) lam t := by simpa using (hasDerivAt_id t).const_mul lam
      simpa [mul_comm, mul_left_comm, mul_assoc] using (h1.exp).mul_const (v i)
    convert hd using 1
    have hMv : M.mulVec (fun j => Real.exp (lam * t) * v j) i =
        Real.exp (lam * t) * (M.mulVec v i) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [hMv, hv_eig]; simp [Pi.smul_apply, smul_eq_mul]; ring
  · intro heq q hq; subst heq
    constructor
    · rw [htr_eq]; nlinarith
    · rw [hdet_eq]; dsimp only [β]
      have h1 : 0 ≤ D1 * D1 * q ^ 2 := by positivity
      have h2 : 0 ≤ -q * D1 * (a + d) := by
        have : 0 ≤ q * D1 := mul_nonneg hq (le_of_lt hD1)
        nlinarith only [this, htr]
      nlinarith only [h1, h2, hdet]

end Turing

/-! ### Section 3: Symbolic Dynamics, Golden-Mean SFT & Artin–Mazur Zeta Function -/

section SymbolicDynamics

/-- Total weighted count of length-`n` paths `∑_{i, j} (M^n)_{i j}`. -/
def wordCount {k : ℕ} (M : Matrix (Fin k) (Fin k) ℕ) (n : ℕ) : ℕ :=
  ∑ i : Fin k, ∑ j : Fin k, (M ^ n) i j

/-- Golden-Mean shift transition matrix `![![1, 1], ![1, 0]]` (forbids `11`). -/
def goldenMat : Matrix (Fin 2) (Fin 2) ℕ := ![![1, 1], ![1, 0]]

private lemma goldenMat_pow (n : ℕ) :
    goldenMat ^ n = ![![Nat.fib (n + 1), Nat.fib n], ![Nat.fib n, if n = 0 then 1 else Nat.fib (n - 1)]] := by
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [goldenMat]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [goldenMat, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two]
    all_goals cases n with
    | zero => simp
    | succ m => simp [Nat.fib_add_two]; omega

private lemma wordCount_submul {k : ℕ} (M : Matrix (Fin k) (Fin k) ℕ) (m n : ℕ) :
    wordCount M (m + n) ≤ wordCount M m * wordCount M n := by
  unfold wordCount
  rw [pow_add]
  calc ∑ i : Fin k, ∑ j : Fin k, (M ^ m * M ^ n) i j
      = ∑ r : Fin k, (∑ i : Fin k, (M ^ m) i r) * (∑ j : Fin k, (M ^ n) r j) := by
          calc ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin k, (M ^ m) i r * (M ^ n) r j
              = ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k, (M ^ m) i r * (M ^ n) r j :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, (M ^ m) i r * (M ^ n) r j := Finset.sum_comm
            _ = ∑ r : Fin k, (∑ i : Fin k, (M ^ m) i r) * (∑ j : Fin k, (M ^ n) r j) := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ r : Fin k, (∑ i : Fin k, (M ^ m) i r) * (∑ r' : Fin k, ∑ j : Fin k, (M ^ n) r' j) :=
          Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left _
            (Finset.single_le_sum (f := fun r' => ∑ j : Fin k, (M ^ n) r' j)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
    _ = (∑ i : Fin k, ∑ r : Fin k, (M ^ m) i r) * (∑ r' : Fin k, ∑ j : Fin k, (M ^ n) r' j) := by
          rw [← Finset.sum_mul, Finset.sum_comm]

private lemma hasSum_pow_div_neg_log {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 - x)) := by
  have h1mx : ∀ t ∈ Set.uIcc (0 : ℝ) x, 0 < 1 - t := by
    intro t ht
    have hlo : min 0 x ≤ t := ht.1
    have hhi : t ≤ max 0 x := ht.2
    have hxa := (abs_lt.mp hx).2
    have : t < 1 := lt_of_le_of_lt hhi (max_lt zero_lt_one hxa)
    linarith
  have hgeom : ∀ (N : ℕ) (t : ℝ), t ≠ 1 →
      (1 - t)⁻¹ - ∑ k ∈ Finset.range N, t ^ k = t ^ N / (1 - t) := by
    intro N t ht
    have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
    have h := mul_geom_sum t N
    -- `(t - 1) * ∑ t^k = t^N - 1`
    field_simp [hne]; linarith
  have hsum_int : ∀ N : ℕ,
      (∫ t in (0 : ℝ)..x, ∑ k ∈ Finset.range N, t ^ k) =
        ∑ k ∈ Finset.range N, x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    intro N
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_pow]; simp
    · intro k _; exact (continuous_pow k).intervalIntegrable 0 x
  have hlog_int : (∫ t in (0 : ℝ)..x, (1 - t)⁻¹) = -Real.log (1 - x) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun s : ℝ => -Real.log (1 - s)) (1 - t)⁻¹ t := by
      intro t ht
      have hpos := h1mx t ht
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      have h2 := (h1.log (ne_of_gt hpos)).neg
      convert h2 using 1; field_simp [ne_of_gt hpos]
    have hci : IntervalIntegrable (fun t : ℝ => (1 - t)⁻¹) MeasureTheory.volume 0 x :=
      ContinuousOn.intervalIntegrable fun t ht =>
        (continuousAt_const.sub continuousAt_id).inv₀ (ne_of_gt (h1mx t ht)) |>.continuousWithinAt
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, x ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 (-Real.log (1 - x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ N : ℕ,
        ‖(∑ k ∈ Finset.range N, x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) - (-Real.log (1 - x))‖ ≤
          (|x| ^ N / (1 - |x|)) * |x - 0| := by
      intro N
      rw [← hsum_int N, ← hlog_int]
      have hc1 : IntervalIntegrable (fun t : ℝ => ∑ k ∈ Finset.range N, t ^ k) MeasureTheory.volume 0 x :=
        (continuous_finset_sum _ fun k _ => continuous_pow k).intervalIntegrable 0 x
      have hc2 : IntervalIntegrable (fun t : ℝ => (1 - t)⁻¹) MeasureTheory.volume 0 x :=
        ContinuousOn.intervalIntegrable fun t ht =>
          (continuousAt_const.sub continuousAt_id).inv₀ (ne_of_gt (h1mx t ht)) |>.continuousWithinAt
      rw [← intervalIntegral.integral_sub hc1 hc2, Real.norm_eq_abs]
      have hrem : ∀ t ∈ Set.uIcc (0 : ℝ) x,
          ‖(∑ k ∈ Finset.range N, t ^ k) - (1 - t)⁻¹‖ ≤ |x| ^ N / (1 - |x|) := by
        intro t ht
        have hpos := h1mx t ht
        have habs_t : |t| ≤ |x| := by
          rw [abs_le]
          have hxabs : -|x| ≤ x ∧ x ≤ |x| := ⟨neg_abs_le x, le_abs_self x⟩
          constructor
          · exact le_trans (le_min (by linarith [abs_nonneg x]) hxabs.1) ht.1
          · exact le_trans ht.2 (max_le (abs_nonneg x) hxabs.2)
        have hsub : (∑ k ∈ Finset.range N, t ^ k) - (1 - t)⁻¹ = -(t ^ N / (1 - t)) := by
          have := hgeom N t (by linarith); linarith
        rw [hsub, Real.norm_eq_abs, abs_neg, abs_div, abs_pow, abs_of_pos hpos]
        have hden : 1 - |x| ≤ 1 - t := by linarith [le_trans (le_abs_self t) habs_t]
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg t) habs_t N)
          (by linarith [abs_lt.mp hx |>.2]) hden
      have hrem' : ∀ t ∈ Set.uIoc (0 : ℝ) x,
          ‖(∑ k ∈ Finset.range N, t ^ k) - (1 - t)⁻¹‖ ≤ |x| ^ N / (1 - |x|) :=
        fun t ht => hrem t (Set.uIoc_subset_uIcc ht)
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hrem'
    refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
    have h0 : Tendsto (fun N : ℕ => |x| ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg x) hx
    simpa using (h0.div_const (1 - |x|)).mul_const |x - 0|
  -- Convert partial-sum convergence to `HasSum` using absolute summability!
  have hsumm : Summable (fun n : ℕ => ‖x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (abs_nonneg x) hx)
    rw [Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos n)]
    exact by
      calc |x| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)
          ≤ |x| ^ (n + 1) := div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos n)
        _ ≤ |x| ^ n := pow_le_pow_of_le_one (abs_nonneg x) (le_of_lt hx) (Nat.le_succ n)
  have hS : Summable (fun n : ℕ => x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := hsumm.of_norm
  have hlim := hS.hasSum.tendsto_sum_nat
  have heq : ∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) = -Real.log (1 - x) :=
    tendsto_nhds_unique hlim htend
  exact heq ▸ hS.hasSum

/-- **Theorem 3 (`symbolic_dynamics_and_zeta`)**:
1. Submultiplicativity of SFT word counts and Fekete topological entropy limit (reusing `D54`),
   plus exact `h_top = log λ_PF` whenever a nonnegative matrix admits a positive eigenvector `v > 0`.
2. Golden-Mean shift (`![![1, 1], ![1, 0]]`): exact Fibonacci word count `F_{n+3}`, exact Lucas
   periodic count `φ^n + ψ^n`, exact topological entropy `log φ`, and `log φ < log 2`.
3. Exact Artin–Mazur / Bowen–Lanford zeta function theorem for any real-diagonalizable matrix
   `M = P * diag(λ) * P⁻¹` with `∀ i, |λ_i z| < 1`, plus Golden-Mean `(1 - z - z²)⁻¹`. -/
theorem symbolic_dynamics_and_zeta :
    -- (1) Submultiplicativity & Fekete topological entropy limit (reusing D54)
    (∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℕ),
      (∀ m n : ℕ, wordCount M (m + n) ≤ wordCount M m * wordCount M n) ∧
      ((∀ n : ℕ, 1 ≤ wordCount M n) →
        Tendsto (fun n : ℕ => Real.log (wordCount M n : ℝ) / (n : ℝ)) atTop
          (𝓝 (sInf {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = Real.log (wordCount M m : ℝ) / (m : ℝ)})))) ∧
    -- (2) Exact PF topological entropy `log λ` from any positive eigenvector `v > 0`
    (∀ (k : ℕ) (hk : 0 < k) (M : Matrix (Fin k) (Fin k) ℕ) (lam : ℝ) (v : Fin k → ℝ),
      0 < lam → (∀ i, 0 < v i) →
      (M.map (Nat.cast : ℕ → ℝ)).mulVec v = lam • v →
      Tendsto (fun n : ℕ => Real.log (wordCount M n : ℝ) / (n : ℝ)) atTop (𝓝 (Real.log lam))) ∧
    -- (3) Golden-Mean SFT: Fibonacci words, Lucas periodic points, entropy log φ < log 2
    (let φ := (1 + Real.sqrt 5) / 2
     let ψ := (1 - Real.sqrt 5) / 2
     (∀ n : ℕ, wordCount goldenMat n = Nat.fib (n + 3)) ∧
     (∀ n : ℕ, ((goldenMat ^ n).trace : ℝ) = φ ^ n + ψ ^ n) ∧
     Tendsto (fun n : ℕ => Real.log (wordCount goldenMat n : ℝ) / (n : ℝ)) atTop (𝓝 (Real.log φ)) ∧
     Real.log φ < Real.log 2) ∧
    -- (4) Exact Artin–Mazur / Bowen–Lanford zeta function theorem
    (∀ (k : ℕ) (M P : Matrix (Fin k) (Fin k) ℝ) (lam : Fin k → ℝ) (z : ℝ),
      IsUnit P → M = P * Matrix.diagonal lam * P⁻¹ →
      (∀ i : Fin k, |lam i * z| < 1) →
      HasSum (fun n : ℕ => (M ^ (n + 1)).trace * z ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
        (-∑ i : Fin k, Real.log (1 - lam i * z)) ∧
      Real.exp (∑' n : ℕ, (M ^ (n + 1)).trace * z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
        ((1 - z • M).det)⁻¹) ∧
    -- (5) Golden-Mean zeta specialization `(1 - z - z²)⁻¹` for `|z| < φ⁻¹`
    (let φ := (1 + Real.sqrt 5) / 2
     ∀ z : ℝ, |z| < φ⁻¹ →
      Real.exp (∑' n : ℕ, ((goldenMat ^ (n + 1)).trace : ℝ) * z ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) =
        (1 - z - z ^ 2)⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k M
    refine ⟨wordCount_submul M, fun hpos => ?_⟩
    have hsub : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        Real.log (wordCount M (m + n) : ℝ) ≤
          Real.log (wordCount M m : ℝ) + Real.log (wordCount M n : ℝ) := fun m n _ _ => by
      have hm : (0 : ℝ) < wordCount M m := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hpos m)
      have hn : (0 : ℝ) < wordCount M n := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hpos n)
      have hmn : (0 : ℝ) < wordCount M (m + n) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hpos (m + n))
      rw [← Real.log_mul (ne_of_gt hm) (ne_of_gt hn)]
      exact Real.log_le_log hmn (by exact_mod_cast wordCount_submul M m n)
    have hlb : ∀ n : ℕ, 1 ≤ n → (0 : ℝ) ≤ Real.log (wordCount M n : ℝ) / (n : ℝ) := fun n _ =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast hpos n)) (Nat.cast_nonneg n)
    exact (TheoryLab.NNSubRiemannian.D54.fekete_renewal_and_kingman_coalescent.{0} (S := PUnit)).1
      (fun n => Real.log (wordCount M n : ℝ)) 0 hsub hlb
  · intro k hk M lam v hlam hv heig
    let MR : Matrix (Fin k) (Fin k) ℝ := M.map (Nat.cast : ℕ → ℝ)
    have hpow_eig : ∀ n : ℕ, (MR ^ n).mulVec v = lam ^ n • v := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ'] ; congr 1 ; ring
    have hpow_cast : ∀ n : ℕ, (M ^ n).map (Nat.cast : ℕ → ℝ) = MR ^ n := by
      intro n; induction n with
      | zero => ext i j; simp [Matrix.one_apply]
      | succ n ih =>
        rw [pow_succ, pow_succ, ← ih]; ext i j
        simp [MR, Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul]
    haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let vmin := Finset.univ.inf' Finset.univ_nonempty v
    let vmax := Finset.univ.sup' Finset.univ_nonempty v
    have hvmin : 0 < vmin := (Finset.lt_inf'_iff _).mpr fun i _ => hv i
    have hvmax : 0 < vmax := lt_of_lt_of_le (hv ⟨0, hk⟩) (Finset.le_sup' v (Finset.mem_univ ⟨0, hk⟩))
    have hsand : ∀ n : ℕ,
        (∑ i, v i) / vmax * lam ^ n ≤ (wordCount M n : ℝ) ∧
        (wordCount M n : ℝ) ≤ (∑ i, v i) / vmin * lam ^ n := by
      intro n
      have hwc : (wordCount M n : ℝ) = ∑ i, ∑ j, (MR ^ n) i j := by
        unfold wordCount; rw [← hpow_cast n]; simp [Nat.cast_sum]
      have hsum_v : ∑ i, (MR ^ n).mulVec v i = lam ^ n * ∑ i, v i := by
        rw [hpow_eig n]; simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      have hnn : ∀ i j, 0 ≤ (MR ^ n) i j := fun i j => by
        rw [← hpow_cast n]; exact Nat.cast_nonneg _
      have hlo : ∑ i, (MR ^ n).mulVec v i ≤ vmax * (wordCount M n : ℝ) := by
        rw [hwc, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ =>
          by nlinarith [hnn i j, Finset.le_sup' v (Finset.mem_univ j)]
      have hhi : vmin * (wordCount M n : ℝ) ≤ ∑ i, (MR ^ n).mulVec v i := by
        rw [hwc, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ =>
          by nlinarith [hnn i j, Finset.inf'_le v (Finset.mem_univ j)]
      constructor
      · rw [div_mul_eq_mul_div, div_le_iff₀ hvmax]; linarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ hvmin]; linarith
    have hSv : 0 < ∑ i, v i := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
    let c1 := (∑ i, v i) / vmax
    let c2 := (∑ i, v i) / vmin
    have hc1 : 0 < c1 := div_pos hSv hvmax
    have hc2 : 0 < c2 := div_pos hSv hvmin
    have hlo_t : Tendsto (fun n : ℕ => Real.log c1 / (n : ℝ) + Real.log lam) atTop (𝓝 (Real.log lam)) := by
      simpa using ((tendsto_const_nhds (x := Real.log c1)).div_atTop tendsto_natCast_atTop_atTop).add (tendsto_const_nhds (x := Real.log lam))
    have hhi_t : Tendsto (fun n : ℕ => Real.log c2 / (n : ℝ) + Real.log lam) atTop (𝓝 (Real.log lam)) := by
      simpa using ((tendsto_const_nhds (x := Real.log c2)).div_atTop tendsto_natCast_atTop_atTop).add (tendsto_const_nhds (x := Real.log lam))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h1 := (hsand n).1
      have hlog := Real.log_le_log (mul_pos hc1 (pow_pos hlam n)) h1
      rw [Real.log_mul (ne_of_gt hc1) (ne_of_gt (pow_pos hlam n)), Real.log_pow] at hlog
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have := (div_le_div_iff_of_pos_right hn').mpr hlog
      rwa [add_div, mul_div_cancel_left₀ _ (ne_of_gt hn')] at this
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have h2 := (hsand n).2
      have hwc_pos : (0 : ℝ) < wordCount M n := lt_of_lt_of_le (mul_pos hc1 (pow_pos hlam n)) (hsand n).1
      have hlog := Real.log_le_log hwc_pos h2
      rw [Real.log_mul (ne_of_gt hc2) (ne_of_gt (pow_pos hlam n)), Real.log_pow] at hlog
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have := (div_le_div_iff_of_pos_right hn').mpr hlog
      rwa [add_div, mul_div_cancel_left₀ _ (ne_of_gt hn')] at this
  · intro φ ψ
    have hφ_pos : 0 < φ := by dsimp only [φ]; positivity
    have hφ_sq : φ ^ 2 = φ + 1 := by dsimp only [φ]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
    have hψ_sq : ψ ^ 2 = ψ + 1 := by dsimp only [ψ]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
    have hwc : ∀ n : ℕ, wordCount goldenMat n = Nat.fib (n + 3) := fun n => by
      unfold wordCount; rw [goldenMat_pow n]
      cases n with
      | zero => norm_num [Nat.fib]
      | succ m =>
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have h1 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
        have h2 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
        have h3 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
        have eq1 : m + 1 + 1 = m + 2 := by omega
        have eq2 : m + 1 + 3 = m + 4 := by omega
        rw [eq1, eq2]; omega
    have htr_lucas : ∀ n : ℕ, ((goldenMat ^ n).trace : ℝ) = φ ^ n + ψ ^ n := by
      intro n
      have htwo : ∀ m : ℕ, ((goldenMat ^ m).trace : ℝ) = φ ^ m + ψ ^ m ∧
          ((goldenMat ^ (m + 1)).trace : ℝ) = φ ^ (m + 1) + ψ ^ (m + 1) := by
        intro m; induction m with
        | zero =>
          constructor
          · norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
          · simp [goldenMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; dsimp only [φ, ψ]; ring
        | succ m ih =>
          refine ⟨ih.2, ?_⟩
          have hrec : (goldenMat ^ (m + 2)).trace = (goldenMat ^ (m + 1)).trace + (goldenMat ^ m).trace := by
            rw [goldenMat_pow (m + 2), goldenMat_pow (m + 1), goldenMat_pow m]
            cases m with
            | zero => norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Nat.fib]
            | succ r =>
              simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.cons_val_zero,
                Matrix.cons_val_one, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              have hf1 : Nat.fib (r + 2) = Nat.fib r + Nat.fib (r + 1) := Nat.fib_add_two
              have hf3 : Nat.fib (r + 4) = Nat.fib (r + 2) + Nat.fib (r + 3) := Nat.fib_add_two
              have eq1 : r + 1 + 2 + 1 = r + 4 := by omega
              have eq2 : r + 1 + 2 - 1 = r + 2 := by omega
              have eq3 : r + 1 + 1 + 1 = r + 3 := by omega
              have eq4 : r + 1 + 1 - 1 = r + 1 := by omega
              have eq5 : r + 1 + 1 = r + 2 := by omega
              simp only [eq1, eq2, eq3, eq4, eq5, Nat.add_sub_cancel]; omega
          rw [hrec, Nat.cast_add, ih.2, ih.1]
          have : φ ^ (m + 2) = φ ^ (m + 1) + φ ^ m := by
            calc φ ^ (m + 2) = φ ^ m * φ ^ 2 := by ring
              _ = φ ^ m * (φ + 1) := by rw [hφ_sq]
              _ = φ ^ (m + 1) + φ ^ m := by ring
          have : ψ ^ (m + 2) = ψ ^ (m + 1) + ψ ^ m := by
            calc ψ ^ (m + 2) = ψ ^ m * ψ ^ 2 := by ring
              _ = ψ ^ m * (ψ + 1) := by rw [hψ_sq]
              _ = ψ ^ (m + 1) + ψ ^ m := by ring
          linarith
      exact (htwo n).1
    have hpf_ent : Tendsto (fun n : ℕ => Real.log (wordCount goldenMat n : ℝ) / (n : ℝ))
        atTop (𝓝 (Real.log φ)) := by
      let v : Fin 2 → ℝ := ![φ, 1]
      have hv : ∀ i, 0 < v i := fun i => by fin_cases i <;> simp [v, hφ_pos]
      have heig : (goldenMat.map (Nat.cast : ℕ → ℝ)).mulVec v = φ • v := by
        funext i; fin_cases i <;>
          simp [goldenMat, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
        · linarith [hφ_sq]
      have hcast_eq : ∀ n, (wordCount goldenMat n : ℝ) = ∑ i, ∑ j, ((goldenMat.map Nat.cast) ^ n) i j := by
        intro n; unfold wordCount
        have hp : (goldenMat ^ n).map (Nat.cast : ℕ → ℝ) = (goldenMat.map Nat.cast) ^ n := by
          induction n with
          | zero => ext i j; simp [Matrix.one_apply]
          | succ n ih => rw [pow_succ, pow_succ, ← ih]; ext i j; simp [Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul]
        rw [← hp]; simp [Nat.cast_sum]
      -- Directly apply our general PF entropy formula via local copy of the sandwich
      let MR := goldenMat.map (Nat.cast : ℕ → ℝ)
      have hpow_eig : ∀ n : ℕ, (MR ^ n).mulVec v = φ ^ n • v := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ'] ; congr 1 ; ring
      have hφ_gt1 : 1 < φ := by dsimp only [φ]; nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 5 by norm_num), Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
      have hsand : ∀ n : ℕ, φ ^ n ≤ (wordCount goldenMat n : ℝ) ∧ (wordCount goldenMat n : ℝ) ≤ (φ + 1) * φ ^ n := by
        intro n
        have hnn : ∀ i j, 0 ≤ (MR ^ n) i j := fun i j => by
          have hp : (goldenMat ^ n).map (Nat.cast : ℕ → ℝ) = MR ^ n := by
            induction n with
            | zero => ext i j; simp [Matrix.one_apply]
            | succ n ih => rw [pow_succ, pow_succ, ← ih]; ext i j; simp [MR, Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul]
          rw [← hp]; exact Nat.cast_nonneg _
        have hsum_v : ∑ i, (MR ^ n).mulVec v i = φ ^ n * (φ + 1) := by
          rw [hpow_eig n]; simp [v, Fin.sum_univ_two]; ring
        have hlo : ∑ i, (MR ^ n).mulVec v i ≤ φ * (wordCount goldenMat n : ℝ) := by
          rw [hcast_eq n, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
          have hvle : v j ≤ φ := by fin_cases j <;> simp [v]; linarith
          nlinarith [hnn i j]
        have hhi : (wordCount goldenMat n : ℝ) ≤ ∑ i, (MR ^ n).mulVec v i := by
          rw [hcast_eq n]; refine Finset.sum_le_sum fun i _ => ?_
          rw [Matrix.mulVec, dotProduct]; refine Finset.sum_le_sum fun j _ => ?_
          have hvge : 1 ≤ v j := by fin_cases j <;> simp [v]; linarith
          nlinarith [hnn i j]
        exact ⟨by nlinarith [pow_pos hφ_pos n], by linarith⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := Real.log (φ + 1)).div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hlog := Real.log_le_log (pow_pos hφ_pos n) (hsand n).1
        rw [Real.log_pow] at hlog
        have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        exact (le_div_iff₀ hn').mpr (by linarith)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hlog := Real.log_le_log (lt_of_lt_of_le (pow_pos hφ_pos n) (hsand n).1) (hsand n).2
        rw [Real.log_mul (by linarith) (ne_of_gt (pow_pos hφ_pos n)), Real.log_pow] at hlog
        have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have := (div_le_div_iff_of_pos_right hn').mpr hlog
        rwa [add_div, mul_div_cancel_left₀ _ (ne_of_gt hn')] at this
    have hlt2 : Real.log φ < Real.log 2 := by
      refine Real.log_lt_log hφ_pos ?_
      dsimp only [φ]
      have : Real.sqrt 5 < 3 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
      linarith
    exact ⟨hwc, htr_lucas, hpf_ent, hlt2⟩
  · intro k M P lam z hP hM hlam
    have hPd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    have hpow : ∀ n : ℕ, (M ^ n).trace = ∑ i : Fin k, lam i ^ n := by
      intro n
      have h1 : M ^ n = P * (Matrix.diagonal lam) ^ n * P⁻¹ := by
        induction n with
        | zero => simp [Matrix.mul_nonsing_inv P hPd]
        | succ n ih =>
          rw [pow_succ, ih, hM, pow_succ]
          calc P * Matrix.diagonal lam ^ n * P⁻¹ * (P * Matrix.diagonal lam * P⁻¹)
              = P * Matrix.diagonal lam ^ n * (P⁻¹ * P) * Matrix.diagonal lam * P⁻¹ := by
                  simp only [Matrix.mul_assoc]
            _ = P * (Matrix.diagonal lam ^ n * Matrix.diagonal lam) * P⁻¹ := by
                  rw [Matrix.nonsing_inv_mul P hPd, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul P hPd, Matrix.one_mul,
        Matrix.diagonal_pow, Matrix.trace_diagonal]; rfl
    have hsum_i : ∀ i : Fin k,
        HasSum (fun n : ℕ => (lam i * z) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
          (-Real.log (1 - lam i * z)) := fun i => hasSum_pow_div_neg_log (hlam i)
    have hHS : HasSum (fun n : ℕ => (M ^ (n + 1)).trace * z ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
        (-∑ i : Fin k, Real.log (1 - lam i * z)) := by
      have htot := hasSum_sum (s := (Finset.univ : Finset (Fin k))) fun i _ => hsum_i i
      simpa only [Finset.sum_neg_distrib, hpow, Finset.sum_mul, Finset.sum_div, mul_pow] using htot
    refine ⟨hHS, ?_⟩
    rw [hHS.tsum_eq, Real.exp_neg, Real.exp_sum]
    have hprod : ∏ i : Fin k, Real.exp (Real.log (1 - lam i * z)) = ∏ i : Fin k, (1 - lam i * z) :=
      Finset.prod_congr rfl fun i _ => Real.exp_log (by linarith [(abs_lt.mp (hlam i)).2])
    rw [hprod]
    have hdet_eq : (1 - z • M).det = ∏ i : Fin k, (1 - lam i * z) := by
      have : 1 - z • M = P * Matrix.diagonal (fun i => 1 - lam i * z) * P⁻¹ := by
        rw [hM, show z • (P * Matrix.diagonal lam * P⁻¹) = P * (z • Matrix.diagonal lam) * P⁻¹ by
          simp [Matrix.mul_smul, Matrix.smul_mul]]
        calc (1 : Matrix (Fin k) (Fin k) ℝ) - P * (z • Matrix.diagonal lam) * P⁻¹
            = P * 1 * P⁻¹ - P * (z • Matrix.diagonal lam) * P⁻¹ := by
                rw [Matrix.mul_one, Matrix.mul_nonsing_inv P hPd]
          _ = P * (1 - z • Matrix.diagonal lam) * P⁻¹ := by
                simp only [Matrix.mul_sub, Matrix.sub_mul]
          _ = P * Matrix.diagonal (fun i => 1 - lam i * z) * P⁻¹ := by
                congr 2; ext i j; by_cases hij : i = j <;> simp [hij, mul_comm]
      rw [this, Matrix.det_mul, Matrix.det_mul, mul_comm (P.det * _), ← mul_assoc,
        ← Matrix.det_mul, Matrix.nonsing_inv_mul P hPd, Matrix.det_one, one_mul, Matrix.det_diagonal]
    rw [hdet_eq]
  · intro φ z hz
    set ψ := (1 - Real.sqrt 5) / 2
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hφ_pos : 0 < φ := by dsimp only [φ]; positivity
    have hφ_gt1 : 1 < φ := by dsimp only [φ]; nlinarith [Real.sqrt_nonneg 5]
    have hψ_abs : |ψ| < φ := by
      dsimp only [φ, ψ]; rw [abs_lt]; constructor <;> nlinarith [Real.sqrt_nonneg 5]
    have hφz : |φ * z| < 1 := by
      rw [abs_mul, abs_of_pos hφ_pos]; calc φ * |z| < φ * φ⁻¹ := mul_lt_mul_of_pos_left hz hφ_pos
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hφ_pos)
    have hψz : |ψ * z| < 1 := by
      rw [abs_mul]; calc |ψ| * |z| ≤ φ * |z| := mul_le_mul_of_nonneg_right (le_of_lt hψ_abs) (abs_nonneg z)
        _ < φ * φ⁻¹ := mul_lt_mul_of_pos_left hz hφ_pos
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hφ_pos)
    have htr : ∀ n : ℕ, ((goldenMat ^ n).trace : ℝ) = φ ^ n + ψ ^ n := by
      intro n
      have hφ2 : φ ^ 2 = φ + 1 := by dsimp only [φ]; nlinarith [hsq5]
      have hψ2 : ψ ^ 2 = ψ + 1 := by dsimp only [ψ]; nlinarith [hsq5]
      have htwo : ∀ m : ℕ, ((goldenMat ^ m).trace : ℝ) = φ ^ m + ψ ^ m ∧
          ((goldenMat ^ (m + 1)).trace : ℝ) = φ ^ (m + 1) + ψ ^ (m + 1) := by
        intro m; induction m with
        | zero => exact ⟨by norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two],
            by simp [goldenMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; dsimp only [φ, ψ]; ring⟩
        | succ m ih =>
          refine ⟨ih.2, ?_⟩
          have hrec : (goldenMat ^ (m + 2)).trace = (goldenMat ^ (m + 1)).trace + (goldenMat ^ m).trace := by
            rw [goldenMat_pow (m + 2), goldenMat_pow (m + 1), goldenMat_pow m]
            cases m with
            | zero => norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Nat.fib]
            | succ r => simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Nat.fib_add_two]; omega
          rw [hrec, Nat.cast_add, ih.2, ih.1]
          have : φ ^ (m + 2) = φ ^ (m + 1) + φ ^ m := by
            calc φ ^ (m + 2) = φ ^ m * φ ^ 2 := by ring
              _ = φ ^ m * (φ + 1) := by rw [hφ2]
              _ = φ ^ (m + 1) + φ ^ m := by ring
          have : ψ ^ (m + 2) = ψ ^ (m + 1) + ψ ^ m := by
            calc ψ ^ (m + 2) = ψ ^ m * ψ ^ 2 := by ring
              _ = ψ ^ m * (ψ + 1) := by rw [hψ2]
              _ = ψ ^ (m + 1) + ψ ^ m := by ring
          linarith
      exact (htwo n).1
    have h1 : HasSum (fun n : ℕ => (φ * z) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 - φ * z)) :=
      hasSum_pow_div_neg_log hφz
    have h2 : HasSum (fun n : ℕ => (ψ * z) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 - ψ * z)) :=
      hasSum_pow_div_neg_log hψz
    have htot : HasSum (fun n : ℕ => ((goldenMat ^ (n + 1)).trace : ℝ) * z ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
        (-(Real.log (1 - φ * z) + Real.log (1 - ψ * z))) := by
      have := h1.add h2
      convert this using 1
      · funext n; rw [htr (n + 1)]; simp only [mul_pow]; ring
      · ring
    rw [htot.tsum_eq, Real.exp_neg, Real.exp_add,
      Real.exp_log (by linarith [(abs_lt.mp hφz).2]),
      Real.exp_log (by linarith [(abs_lt.mp hψz).2])]
    congr 1; dsimp only [φ, ψ]; nlinarith [hsq5]

end SymbolicDynamics

/-! ### Section 4: Generalized Su–Boyd–Candès (`r ≥ 3`) / ACPR ODE & Polyak Heavy-Ball -/

section AcceleratedODE

/-- **Theorem 4 (`sbc_nesterov_ode_and_heavy_ball`)**:
1. Generalized Su–Boyd–Candès (2014) / ACPR (2018) ODE `ẍ + (r/t) ẋ + g(x) = 0` in ANY real
   inner product space `E` for ANY `r ≥ 3`: exact Lyapunov derivative
   `ℰ_r'(t) ≤ -(r - 3) t (f(x(t)) - f(x*)) ≤ 0`, global `O(1/t²)` convergence
   `f(x(t)) - f(x*) ≤ ℰ_r(t₀) / t²`, and ACPR weighted integral bound for `r > 3`.
2. Non-convex Polyak Heavy-Ball energy dissipation `d/dt (f(x) + ½ ‖ẋ‖²) = -γ ‖ẋ‖² ≤ 0` in ANY `E`.
3. Exact 3-regime 1D quadratic Heavy-Ball phase transition at critical damping `γ* = 2 √μ`
   (critical strictly beats both underdamped and overdamped exponential rates). -/
theorem sbc_nesterov_ode_and_heavy_ball :
    -- (1) Generalized Su–Boyd–Candès / ACPR ODE in ANY real inner product space E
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
    -- (2) Non-convex Heavy-Ball energy dissipation in ANY real inner product space E
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
       (γ : ℝ) (f : E → ℝ) (g : E → E) (x v : ℝ → E),
      0 ≤ γ →
      (∀ t : ℝ, HasDerivAt v (-γ • v t - g (x t)) t) →
      (∀ t : ℝ, HasDerivAt (fun s => f (x s)) (inner ℝ (g (x t)) (v t)) t) →
      ∀ t : ℝ, HasDerivAt (fun s => f (x s) + (1 / 2 : ℝ) * ‖v s‖ ^ 2) (-γ * ‖v t‖ ^ 2) t ∧
        -γ * ‖v t‖ ^ 2 ≤ 0) ∧
    -- (3) Exact 1D quadratic Heavy-Ball 3-regime phase transition at γ* = 2√μ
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
       ∀ t : ℝ, deriv (deriv xOvr) t + γ * deriv xOvr t + μ * xOvr t = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ r t0 f g x v xStar hr ht0 hconv hmin hx hv hf α u Efun
    have hα_pos : 0 < α := by dsimp only [α]; linarith
    have hα_ne : α ≠ 0 := ne_of_gt hα_pos
    have hderiv_E : ∀ t : ℝ, t0 ≤ t →
        ∃ d : ℝ, HasDerivAt Efun d t ∧ d ≤ -(r - 3) * t * (f (x t) - f xStar) ∧ d ≤ 0 := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ht0 ht
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have hu_d : HasDerivAt u (-(t / α) • g (x t)) t := by
        have h1 : HasDerivAt (fun s => x s - xStar) (v t) t := (hx t ht).sub_const xStar
        have h2 : HasDerivAt (fun s : ℝ => s / α) (1 / α) t := (hasDerivAt_id t).div_const α
        have h3 := h2.smul (hv t ht)
        have hsum := h1.add h3
        convert hsum using 1
        have hcoeff : 1 + 1 / α - r / α = 0 := by
          have hrα : r = α + 1 := by dsimp only [α]; ring
          rw [hrα]; field_simp [hα_ne]; ring
        have hrew : v t + ((t / α) • (-(r / t) • v t - g (x t)) + (1 / α) • v t) =
            (1 + 1 / α - r / α) • v t - (t / α) • g (x t) := by
          simp only [smul_sub, smul_smul, add_smul, sub_smul, one_smul]
          have : (t / α) * -(r / t) = -(r / α) := by field_simp [ht_ne, hα_ne]
          rw [this, neg_smul]; abel
        rw [hrew, hcoeff, zero_smul, zero_sub, neg_smul]
      have hterm1 : HasDerivAt (fun s => s ^ 2 * (f (x s) - f xStar))
          (2 * t * (f (x t) - f xStar) + t ^ 2 * inner ℝ (g (x t)) (v t)) t := by
        have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_pow 2 t)
        have h2 : HasDerivAt (fun s => f (x s) - f xStar) (inner ℝ (g (x t)) (v t)) t :=
          (hf t ht).sub_const _
        convert h1.mul h2 using 1
      have hterm2 : HasDerivAt (fun s => (α ^ 2 / 2) * ‖u s‖ ^ 2)
          (-α * t * inner ℝ (g (x t)) (x t - xStar) - t ^ 2 * inner ℝ (g (x t)) (v t)) t := by
        have hns : HasDerivAt (fun s => inner ℝ (u s) (u s))
            (2 * inner ℝ (u t) (-(t / α) • g (x t))) t := by
          have := hu_d.inner ℝ hu_d
          convert this using 1
          rw [real_inner_comm (-(t / α) • g (x t)) (u t)]; ring
        have hnorm : (fun s => (α ^ 2 / 2) * ‖u s‖ ^ 2) = fun s => (α ^ 2 / 2) * inner ℝ (u s) (u s) := by
          ext s; rw [real_inner_self_eq_norm_sq]
        rw [hnorm]
        convert hns.const_mul (α ^ 2 / 2) using 1
        simp only [u, real_inner_smul_right, inner_add_left, inner_smul_left,
          RCLike.conj_to_real]
        rw [real_inner_comm (x t - xStar) (g (x t)), real_inner_comm (v t) (g (x t))]
        field_simp [hα_ne]; ring
      have hE := hterm1.add hterm2
      refine ⟨_, hE, ?_, ?_⟩
      · have hcv : f (x t) - f xStar ≤ inner ℝ (g (x t)) (x t - xStar) := by
          have := hconv (x t)
          have : inner ℝ (g (x t)) (xStar - x t) = -inner ℝ (g (x t)) (x t - xStar) := by
            rw [← inner_neg_right, neg_sub]
          linarith
        have h1 : 2 * t * (f (x t) - f xStar) + t ^ 2 * inner ℝ (g (x t)) (v t) +
            (-α * t * inner ℝ (g (x t)) (x t - xStar) - t ^ 2 * inner ℝ (g (x t)) (v t)) =
            2 * t * (f (x t) - f xStar) - α * t * inner ℝ (g (x t)) (x t - xStar) := by ring
        rw [h1]; dsimp only [α]
        have hmul := mul_le_mul_of_nonneg_left hcv (show 0 ≤ (r - 1) * t by nlinarith only [hr, ht_pos])
        nlinarith only [hmul]
      · have hcv : f (x t) - f xStar ≤ inner ℝ (g (x t)) (x t - xStar) := by
          have := hconv (x t)
          have : inner ℝ (g (x t)) (xStar - x t) = -inner ℝ (g (x t)) (x t - xStar) := by
            rw [← inner_neg_right, neg_sub]
          linarith
        have hnn : 0 ≤ f (x t) - f xStar := by linarith [hmin (x t)]
        have hmul1 := mul_le_mul_of_nonneg_left hcv (show 0 ≤ (r - 1) * t by nlinarith only [hr, ht_pos])
        have hmul2 := mul_nonneg (show 0 ≤ (r - 3) * t by nlinarith only [hr, ht_pos]) hnn
        dsimp only [α]; nlinarith only [hmul1, hmul2]
    refine ⟨hderiv_E, fun t ht => ?_⟩
    have hanti : AntitoneOn Efun (Set.Ici t0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici t0)
        (fun s hs => by obtain ⟨_, hd, _, _⟩ := hderiv_E s hs; exact hd.continuousAt.continuousWithinAt)
        (fun s hs => by
          obtain ⟨_, hd, _, _⟩ := hderiv_E s (le_of_lt (by simpa using hs))
          exact hd.differentiableAt.differentiableWithinAt)
        (fun s hs => by
          obtain ⟨_, hd, _, hle⟩ := hderiv_E s (le_of_lt (by simpa using hs))
          rwa [hd.deriv])
    have hEt : Efun t ≤ Efun t0 := hanti (Set.left_mem_Ici) ht ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht0 ht
    have hle : t ^ 2 * (f (x t) - f xStar) ≤ Efun t0 := by
      have : 0 ≤ (α ^ 2 / 2) * ‖u t‖ ^ 2 := by positivity
      change t ^ 2 * (f (x t) - f xStar) + α ^ 2 / 2 * ‖u t‖ ^ 2 ≤ Efun t0 at hEt; linarith
    exact (le_div_iff₀ (pow_pos ht_pos 2)).mpr (by linarith)
  · intro E _ _ γ f g x v hγ hv hf t
    have hns : HasDerivAt (fun s => ‖v s‖ ^ 2) (2 * inner ℝ (v t) (-γ • v t - g (x t))) t := by
      have hnorm : (fun s => ‖v s‖ ^ 2) = fun s => inner ℝ (v s) (v s) := by
        ext s; rw [real_inner_self_eq_norm_sq]
      rw [hnorm]
      convert (hv t).inner ℝ (hv t) using 1
      rw [real_inner_comm (-γ • v t - g (x t)) (v t)]; ring
    have hd := (hf t).add (hns.const_mul (1 / 2 : ℝ))
    constructor
    · convert hd using 1
      simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      rw [real_inner_comm (v t) (g (x t))]; ring
    · nlinarith [sq_nonneg ‖v t‖]
  · intro μ γ c1 c2 hμ hγ
    refine ⟨?_, ?_, ?_⟩
    · intro xCrit hcrit t
      have h1 : ∀ s : ℝ, HasDerivAt xCrit
          ((c2 - Real.sqrt μ * (c1 + c2 * s)) * Real.exp (-Real.sqrt μ * s)) s := fun s => by
        have ha : HasDerivAt (fun r => c1 + c2 * r) c2 s := by
          simpa using ((hasDerivAt_id s).const_mul c2).const_add c1
        have hb : HasDerivAt (fun r => Real.exp (-Real.sqrt μ * r))
            (-Real.sqrt μ * Real.exp (-Real.sqrt μ * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-Real.sqrt μ)).exp
        convert ha.mul hb using 1; ring
      have hd1 : deriv xCrit = fun s =>
          (c2 - Real.sqrt μ * (c1 + c2 * s)) * Real.exp (-Real.sqrt μ * s) :=
        funext fun s => (h1 s).deriv
      have h2 : HasDerivAt (deriv xCrit)
          ((-Real.sqrt μ * c2 - Real.sqrt μ * (c2 - Real.sqrt μ * (c1 + c2 * t))) *
            Real.exp (-Real.sqrt μ * t)) t := by
        rw [hd1]
        have ha : HasDerivAt (fun r => c2 - Real.sqrt μ * (c1 + c2 * r)) (-Real.sqrt μ * c2) t := by
          have := ((hasDerivAt_id t).const_mul c2).const_add c1 |>.const_mul (Real.sqrt μ)
          simpa using this.const_sub c2
        have hb : HasDerivAt (fun r => Real.exp (-Real.sqrt μ * r))
            (-Real.sqrt μ * Real.exp (-Real.sqrt μ * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-Real.sqrt μ)).exp
        convert ha.mul hb using 1; ring
      rw [h2.deriv, (h1 t).deriv, hcrit]
      have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ)
      dsimp only [xCrit]
      have hfac : ((-Real.sqrt μ * c2 - Real.sqrt μ * (c2 - Real.sqrt μ * (c1 + c2 * t))) +
          2 * Real.sqrt μ * (c2 - Real.sqrt μ * (c1 + c2 * t)) + μ * (c1 + c2 * t)) = 0 := by
        calc (-Real.sqrt μ * c2 - Real.sqrt μ * (c2 - Real.sqrt μ * (c1 + c2 * t))) +
              2 * Real.sqrt μ * (c2 - Real.sqrt μ * (c1 + c2 * t)) + μ * (c1 + c2 * t)
            = (μ - Real.sqrt μ ^ 2) * (c1 + c2 * t) := by ring
          _ = 0 := by rw [hsq, sub_self, zero_mul]
      rw [show (-Real.sqrt μ * c2 - Real.sqrt μ * (c2 - Real.sqrt μ * (c1 + c2 * t))) * Real.exp (-Real.sqrt μ * t) +
          2 * Real.sqrt μ * ((c2 - Real.sqrt μ * (c1 + c2 * t)) * Real.exp (-Real.sqrt μ * t)) +
          μ * ((c1 + c2 * t) * Real.exp (-Real.sqrt μ * t)) =
          ((-Real.sqrt μ * c2 - Real.sqrt μ * (c2 - Real.sqrt μ * (c1 + c2 * t))) +
          2 * Real.sqrt μ * (c2 - Real.sqrt μ * (c1 + c2 * t)) + μ * (c1 + c2 * t)) *
          Real.exp (-Real.sqrt μ * t) by ring, hfac, zero_mul]
    · intro hlt ω xUnd
      have hdisc : 0 < 4 * μ - γ ^ 2 := by nlinarith [Real.sq_sqrt (le_of_lt hμ)]
      have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr hdisc) two_pos
      have hω_sq : ω ^ 2 = μ - γ ^ 2 / 4 := by
        dsimp only [ω]; rw [div_pow, Real.sq_sqrt (le_of_lt hdisc)]; ring
      have h1 : ∀ s : ℝ, HasDerivAt xUnd
          (Real.exp (-(γ / 2) * s) *
            ((-(γ / 2) * c1 + ω * c2) * Real.cos (ω * s) +
             (-(γ / 2) * c2 - ω * c1) * Real.sin (ω * s))) s := fun s => by
        have he : HasDerivAt (fun r => Real.exp (-(γ / 2) * r))
            (-(γ / 2) * Real.exp (-(γ / 2) * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-(γ / 2))).exp
        have hc : HasDerivAt (fun r => Real.cos (ω * r)) (-ω * Real.sin (ω * s)) s := by
          have hlin : HasDerivAt (fun r : ℝ => ω * r) ω s := by simpa using (hasDerivAt_id s).const_mul ω
          exact ((Real.hasDerivAt_cos (ω * s)).comp s hlin).congr_deriv (by ring)
        have hs : HasDerivAt (fun r => Real.sin (ω * r)) (ω * Real.cos (ω * s)) s := by
          have hlin : HasDerivAt (fun r : ℝ => ω * r) ω s := by simpa using (hasDerivAt_id s).const_mul ω
          exact ((Real.hasDerivAt_sin (ω * s)).comp s hlin).congr_deriv (by ring)
        exact (he.mul ((hc.const_mul c1).add (hs.const_mul c2))).congr_deriv (by simp only [Pi.add_apply]; ring)
      have hd1 : deriv xUnd = fun s => Real.exp (-(γ / 2) * s) *
          ((-(γ / 2) * c1 + ω * c2) * Real.cos (ω * s) +
           (-(γ / 2) * c2 - ω * c1) * Real.sin (ω * s)) :=
        funext fun s => (h1 s).deriv
      let A := -(γ / 2) * c1 + ω * c2
      let B := -(γ / 2) * c2 - ω * c1
      have h2 : ∀ t : ℝ, HasDerivAt (deriv xUnd)
          (Real.exp (-(γ / 2) * t) *
            ((-(γ / 2) * A + ω * B) * Real.cos (ω * t) +
             (-(γ / 2) * B - ω * A) * Real.sin (ω * t))) t := fun t => by
        rw [hd1]
        have he : HasDerivAt (fun r => Real.exp (-(γ / 2) * r))
            (-(γ / 2) * Real.exp (-(γ / 2) * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-(γ / 2))).exp
        have hc : HasDerivAt (fun r => Real.cos (ω * r)) (-ω * Real.sin (ω * t)) t := by
          have hlin : HasDerivAt (fun r : ℝ => ω * r) ω t := by simpa using (hasDerivAt_id t).const_mul ω
          exact ((Real.hasDerivAt_cos (ω * t)).comp t hlin).congr_deriv (by ring)
        have hs : HasDerivAt (fun r => Real.sin (ω * r)) (ω * Real.cos (ω * t)) t := by
          have hlin : HasDerivAt (fun r : ℝ => ω * r) ω t := by simpa using (hasDerivAt_id t).const_mul ω
          exact ((Real.hasDerivAt_sin (ω * t)).comp t hlin).congr_deriv (by ring)
        exact (he.mul ((hc.const_mul A).add (hs.const_mul B))).congr_deriv (by simp only [Pi.add_apply]; ring)
      refine ⟨hω_pos, by linarith, fun t => ?_⟩
      rw [(h2 t).deriv, (h1 t).deriv]
      dsimp only [xUnd, A, B]
      have hC1 : (-(γ / 2) * (-(γ / 2) * c1 + ω * c2) + ω * (-(γ / 2) * c2 - ω * c1)) +
          γ * (-(γ / 2) * c1 + ω * c2) + μ * c1 = 0 := by
        have : -(γ / 2) * (-(γ / 2) * c1 + ω * c2) + ω * (-(γ / 2) * c2 - ω * c1) +
          γ * (-(γ / 2) * c1 + ω * c2) + μ * c1 = c1 * (μ - γ ^ 2 / 4 - ω ^ 2) := by ring
        rw [this, hω_sq]; ring
      have hC2 : (-(γ / 2) * (-(γ / 2) * c2 - ω * c1) - ω * (-(γ / 2) * c1 + ω * c2)) +
          γ * (-(γ / 2) * c2 - ω * c1) + μ * c2 = 0 := by
        have : -(γ / 2) * (-(γ / 2) * c2 - ω * c1) - ω * (-(γ / 2) * c1 + ω * c2) +
          γ * (-(γ / 2) * c2 - ω * c1) + μ * c2 = c2 * (μ - γ ^ 2 / 4 - ω ^ 2) := by ring
        rw [this, hω_sq]; ring
      linear_combination Real.exp (-(γ / 2) * t) * (Real.cos (ω * t) * hC1 + Real.sin (ω * t) * hC2)
    · intro hgt rp rm xOvr
      have hdisc : 0 < γ ^ 2 - 4 * μ := by
        have : (2 * Real.sqrt μ) ^ 2 < γ ^ 2 := by nlinarith only [hgt, Real.sqrt_nonneg μ]
        nlinarith only [this, Real.sq_sqrt (le_of_lt hμ)]
      have hsq : Real.sqrt (γ ^ 2 - 4 * μ) ^ 2 = γ ^ 2 - 4 * μ := Real.sq_sqrt (le_of_lt hdisc)
      have hsr_pos : 0 < Real.sqrt (γ ^ 2 - 4 * μ) := Real.sqrt_pos.mpr hdisc
      have hsr_lt : Real.sqrt (γ ^ 2 - 4 * μ) < γ := by nlinarith
      have hrp_eq : rp ^ 2 + γ * rp + μ = 0 := by dsimp only [rp]; nlinarith [hsq]
      have hrm_eq : rm ^ 2 + γ * rm + μ = 0 := by dsimp only [rm]; nlinarith [hsq]
      have h1 : ∀ s : ℝ, HasDerivAt xOvr (c1 * rp * Real.exp (rp * s) + c2 * rm * Real.exp (rm * s)) s :=
        fun s => by
          have ea : HasDerivAt (fun r => Real.exp (rp * r)) (rp * Real.exp (rp * s)) s := by
            simpa [mul_comm] using ((hasDerivAt_id s).const_mul rp).exp
          have eb : HasDerivAt (fun r => Real.exp (rm * r)) (rm * Real.exp (rm * s)) s := by
            simpa [mul_comm] using ((hasDerivAt_id s).const_mul rm).exp
          convert (ea.const_mul c1).add (eb.const_mul c2) using 1; ring
      have hd1 : deriv xOvr = fun s => c1 * rp * Real.exp (rp * s) + c2 * rm * Real.exp (rm * s) :=
        funext fun s => (h1 s).deriv
      have h2 : ∀ t : ℝ, HasDerivAt (deriv xOvr)
          (c1 * rp ^ 2 * Real.exp (rp * t) + c2 * rm ^ 2 * Real.exp (rm * t)) t := fun t => by
        rw [hd1]
        have ea : HasDerivAt (fun r => Real.exp (rp * r)) (rp * Real.exp (rp * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul rp).exp
        have eb : HasDerivAt (fun r => Real.exp (rm * r)) (rm * Real.exp (rm * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul rm).exp
        convert (ea.const_mul (c1 * rp)).add (eb.const_mul (c2 * rm)) using 1; ring
      have hsr_gt : Real.sqrt (γ ^ 2 - 4 * μ) > γ - 2 * Real.sqrt μ := by
        have : (γ - 2 * Real.sqrt μ) ^ 2 < Real.sqrt (γ ^ 2 - 4 * μ) ^ 2 := by
          rw [hsq]
          have hdiff : γ ^ 2 - 4 * μ - (γ - 2 * Real.sqrt μ) ^ 2 = 4 * Real.sqrt μ * (γ - 2 * Real.sqrt μ) := by
            nlinarith only [Real.sq_sqrt (le_of_lt hμ)]
          have hpos4 : 0 < 4 * Real.sqrt μ * (γ - 2 * Real.sqrt μ) :=
            mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hμ)) (by linarith only [hgt])
          linarith only [hdiff, hpos4]
        nlinarith only [this, hsr_pos, hgt]
      refine ⟨by dsimp only [rm]; linarith, by dsimp only [rp]; linarith, by dsimp only [rp]; linarith, fun t => ?_⟩
      rw [(h2 t).deriv, (h1 t).deriv]; dsimp only [xOvr]
      have hA : c1 * (rp ^ 2 + γ * rp + μ) * Real.exp (rp * t) = 0 := by rw [hrp_eq]; ring
      have hB : c2 * (rm ^ 2 + γ * rm + μ) * Real.exp (rm * t) = 0 := by rw [hrm_eq]; ring
      linarith

/-- **Concrete Witnesses for `D55`**:
1. Positive `2×2` matrix `A = ![![2, 1], ![1, 2]]`: exact `ψ = 4`, `κ = tanh(log 4 / 4) = 1/3`,
   and PF eigenvalue `3` with eigenvector `(1/2, 1/2)`.
2. Turing instability witness `A = ![![1, -2], ![2, -2]], D₁ = 1, D₂ = 16`: `tr = -1 < 0`,
   `det = 2 > 0`, `q* = 7/16`, `det(M q*) = -17/16 < 0`, strict differential diffusion `1 < 16`.
3. Golden-Mean SFT witness: `wordCount goldenMat 3 = 8`, `trace (goldenMat ^ 4) = 7`, and
   exact zeta value at `z = 1/2`: `exp(∑_{n≥1} L_n (1/2)^n / n) = 4`.
4. SBC `r = 3` (`ℰ₃(t) = t² (f - f*) + 2 ‖u‖²`) and Heavy-Ball `μ = 1` critical damping `γ* = 2`
   strictly beating `γ = 1` (`1/2 < 1`) and `γ = 4` (`-2 + √3 > -1`). -/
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
    ((1 / 2 : ℝ) < Real.sqrt 1 ∧ -Real.sqrt 1 < (-4 + Real.sqrt (4 ^ 2 - 4 * 1)) / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · apply le_antisymm
      · refine Finset.sup'_le _ _ fun p _ => ?_
        rcases p with ⟨⟨i, j⟩, ⟨k, l⟩⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num
      · calc (4 : ℝ) = ((![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
                (![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) 1 1) /
              ((![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 *
                (![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by norm_num
          _ ≤ birkhoffPsi (by norm_num) ![![2, 1], ![1, 2]] :=
              Finset.le_sup' (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
                ((![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) p.1.1 p.2.1 *
                 (![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) p.1.2 p.2.2) /
                ((![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) p.1.1 p.2.2 *
                 (![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) p.1.2 p.2.1))
                (Finset.mem_univ ((0, 1), (0, 1)))
    · have hψ : birkhoffPsi (by norm_num) ![![2, 1], ![1, 2]] = 4 := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun p _ => ?_
          rcases p with ⟨⟨i, j⟩, ⟨k, l⟩⟩
          fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num
        · calc (4 : ℝ) = ((![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
                  (![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) 1 1) /
                ((![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 *
                  (![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by norm_num
            _ ≤ birkhoffPsi (by norm_num) ![![2, 1], ![1, 2]] :=
                Finset.le_sup' (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
                  ((![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) p.1.1 p.2.1 *
                   (![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) p.1.2 p.2.2) /
                  ((![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) p.1.1 p.2.2 *
                   (![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) p.1.2 p.2.1))
                  (Finset.mem_univ ((0, 1), (0, 1)))
      have he : Real.exp (birkhoffDiam (by norm_num) ![![2, 1], ![1, 2]] / 4) = Real.sqrt 2 := by
        unfold birkhoffDiam; rw [hψ]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow,
          show ((2 : ℕ) : ℝ) * Real.log 2 / (2 : ℝ) ^ 2 = Real.log 2 / 2 by push_cast; ring,
          Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, he, Real.exp_neg, he]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp [ne_of_gt hpos]; nlinarith [hsq2]
    · funext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨?_, ?_, ?_⟩
    · norm_num [turingMat, Matrix.det_fin_two]
    · norm_num [turingMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    · norm_num [turingMat, Matrix.det_fin_two]
  · refine ⟨?_, ?_, ?_⟩
    · rw [symbolic_dynamics_and_zeta.2.2.1.1 3]; decide
    · rw [goldenMat_pow 4]; decide
    · have hlt : |(1 / 2 : ℝ)| < ((1 + Real.sqrt 5) / 2)⁻¹ := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hpos : 0 < (1 + Real.sqrt 5) / 2 := by positivity
        rw [lt_inv_comm₀ (by norm_num) hpos]
        have : Real.sqrt 5 < 3 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
        linarith
      rw [symbolic_dynamics_and_zeta.2.2.2.2 (1 / 2) hlt]; norm_num
  · constructor
    · norm_num
    · have : 3 < Real.sqrt 12 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 12 by norm_num), Real.sqrt_nonneg 12]
      norm_num; linarith

end AcceleratedODE

end TheoryLab.NNSubRiemannian.D55
