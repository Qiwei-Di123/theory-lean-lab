import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# D46 (`D-12` | NEW Level-2 Frontier: Statistical-Physics Phase Transitions, Curie–Weiss Mean-Field Ising, Landau Critical Exponents & Glauber Critical Slowing Down)

Bridges `A46` (Hopfield associative memory & energy-based models) directly to equilibrium and
dynamical statistical physics by formalizing the exact Curie–Weiss mean-field Ising model:

1. **Exact Curie–Weiss Free Energy, Self-Consistency & Finite-`N` Large-Deviation Sandwich (`curie_weiss_free_energy_and_self_consistency`)**:
   - Exact 1st & 2nd derivatives on `(-1, 1)`: `f'(m) = -J m - h + β⁻¹ artanh m`,
     `f''(m) = -J + β⁻¹ / (1 - m²)`.
   - Exact mean-field self-consistency `f'(m) = 0 ↔ m = tanh (β (J m + h))`.
   - Exact **non-asymptotic finite-`N` partition-function sandwich** (pure binomial-mode proof,
     NO Stirling needed!): for all `N ≥ 1`, `β > 0`, `J, h : ℝ`,
     `(N + 1)⁻¹ exp(-N β f(m_k)) ≤ Z_N(β, J, h) ≤ (N + 1) exp(-N β fMin)`.

2. **Exact 2nd-Order Phase Transition, Landau Critical Exponents & Hysteresis Spinodal (`curie_weiss_phase_transition_and_landau_exponents`)**:
   - Paramagnetic `β J ≤ 1, h = 0`: strict convexity on `(-1, 1)`, unique minimizer & fixed point `m* = 0`.
   - Ferromagnetic `β J > 1, h = 0`: `f''(0) < 0`, pitchfork bifurcation into **unique** `m* ∈ (0, 1)`
     (and symmetric `-m*`), exact global minimizers with `f(±m*) < f(0)`.
   - **Exact Landau critical exponents**:
     - Quartic critical point `β J = 1`: `f'(0) = f''(0) = f'''(0) = 0`, `f''''(0) = 2 β⁻¹ > 0`.
     - Order-parameter exponent **`β_exp = 1/2`**, exact amplitude **`√3`**:
       `(m*)² ≤ 3 t` for ALL `t = β J - 1 > 0`, and `3 t / (1 + 36 t / 5) ≤ (m*)² ≤ 3 t` for `0 < t ≤ 1/4`.
     - Critical isotherm exponent **`δ = 3`**: at `β J = 1`, `(β⁻¹/3) m³ ≤ h(m) ≤ (β⁻¹/3) m³ + β⁻¹ m⁵ / (5(1 - m²))`.
     - Curie–Weiss susceptibility exponent **`γ = 1`**: for `β J < 1`, exact implicit susceptibility `χ = β / (1 - β J) = 1 / (T - J)`.
   - **Metastable hysteresis spinodal** (`β J > 1`): `m_sp = √(1 - (β J)⁻¹)`,
     `h_sp = J m_sp - β⁻¹ artanh m_sp > 0`: strict bistability (`f'` has 3 zeros and `f` has 2 distinct
     strict local minima) for `|h| < h_sp`, vs. unique stationary point for `|h| > h_sp`.

3. **Exact Glauber Mean-Field ODE Trichotomy & Critical Slowing Down (`glauber_critical_slowing_down_trichotomy`)**:
   - Subcritical `κ < 1`: global exponential decay `|m(t)| ≤ |m₀| exp(-(1 - κ) t)`.
   - Critical `κ = 1` (`0 < m₀ ≤ 1`): exact **algebraic critical slowing down `Θ(1/√t)`**:
     `1 / √(m₀⁻² + (2/3) t) ≤ m(t) ≤ 1 / √(m₀⁻² + (2/7) t)`.
   - Supercritical `κ > 1`: unstable origin repulsion (`m(t) ≥ m₀ exp(c t)` while `m ≤ m*/2`)
     and negative local stability eigenvalue `κ (1 - (m*)²) - 1 < 0` at `±m*`.

4. **Concrete Witnesses (`curie_weiss_d46_witness`)**:
   - Critical `β = 1, J = 1`, ferromagnetic `β = 2, J = 1`, `> 250×` critical slowing down gap at
     `t = 20`, and exact finite `N = 2` Curie–Weiss partition-function sandwich.
-/

open scoped BigOperators

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Core Definitions & Elementary `cwTanh` / `cwArtanh` Calculus -/

/-- Real hyperbolic tangent `tanh x = (e^x - e^{-x}) / (e^x + e^{-x})`. -/
noncomputable def cwTanh (x : ℝ) : ℝ :=
  (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))

/-- Real inverse hyperbolic tangent `artanh m = (1/2) log((1 + m) / (1 - m))`. -/
noncomputable def cwArtanh (m : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + m) / (1 - m))

/-- Binary relative-entropy term `((1+m)/2) log((1+m)/2) + ((1-m)/2) log((1-m)/2)`. -/
noncomputable def binaryEntropyTerm (m : ℝ) : ℝ :=
  ((1 + m) / 2) * Real.log ((1 + m) / 2) + ((1 - m) / 2) * Real.log ((1 - m) / 2)

/-- Curie–Weiss mean-field free energy per spin:
`f(m) = -(J / 2) m² - h m + β⁻¹ * binaryEntropyTerm m`. -/
noncomputable def curieWeissFreeEnergy (β J h m : ℝ) : ℝ :=
  -(J / 2) * m ^ 2 - h * m + β⁻¹ * binaryEntropyTerm m

/-- Exact finite-`N` Curie–Weiss partition function grouped by `k = #{i : s_i = +1}`:
`Z_N(β, J, h) = ∑_{k=0}^N C(N, k) exp(β N ((J / 2) m_k² + h m_k))`, `m_k = (2k - N) / N`. -/
noncomputable def curieWeissZ (N : ℕ) (β J h : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    ((Nat.choose N k : ℕ) : ℝ) *
      Real.exp (β * (N : ℝ) *
        ((J / 2) * (((2 * (k : ℝ) - (N : ℝ)) / (N : ℝ)) ^ 2) +
          h * ((2 * (k : ℝ) - (N : ℝ)) / (N : ℝ))))

lemma cwTanh_zero : cwTanh 0 = 0 := by simp [cwTanh]

lemma cwTanh_neg (x : ℝ) : cwTanh (-x) = -cwTanh x := by
  unfold cwTanh; simp only [neg_neg]; ring

lemma cwArtanh_zero : cwArtanh 0 = 0 := by simp [cwArtanh]

lemma cwArtanh_neg (m : ℝ) : cwArtanh (-m) = -cwArtanh m := by
  unfold cwArtanh
  rw [show (1 + -m) / (1 - -m) = ((1 + m) / (1 - m))⁻¹ by rw [inv_div]; ring,
    Real.log_inv]
  ring

lemma binaryEntropyTerm_neg (m : ℝ) : binaryEntropyTerm (-m) = binaryEntropyTerm m := by
  unfold binaryEntropyTerm; ring_nf

lemma cwTanh_mem_Ioo (x : ℝ) : cwTanh x ∈ Set.Ioo (-1 : ℝ) 1 := by
  unfold cwTanh
  have h1 : 0 < Real.exp x := Real.exp_pos x
  have h2 : 0 < Real.exp (-x) := Real.exp_pos (-x)
  exact ⟨by rw [lt_div_iff₀ (by linarith)]; linarith,
    by rw [div_lt_iff₀ (by linarith)]; linarith⟩

lemma cwTanh_pos {x : ℝ} (hx : 0 < x) : 0 < cwTanh x := by
  unfold cwTanh
  have h1 : 0 < Real.exp x := Real.exp_pos x
  have h2 : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  exact div_pos (by linarith) (by linarith)

lemma cwTanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cwTanh x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [cwTanh_zero]
  · exact (cwTanh_pos hpos).le

lemma hasDerivAt_cwTanh (x : ℝ) : HasDerivAt cwTanh (1 - cwTanh x ^ 2) x := by
  unfold cwTanh
  have h1 := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have hden_pos : 0 < Real.exp x + Real.exp (-x) := by positivity
  refine ((h1.sub h2).div (h1.add h2) (ne_of_gt hden_pos)).congr_deriv ?_
  have hne : Real.exp x + Real.exp (-x) ≠ 0 := ne_of_gt hden_pos
  simp only [Pi.add_apply, Pi.sub_apply]
  field_simp [hne]; ring

lemma cwTanh_strictMono : StrictMono cwTanh :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_cwTanh x).deriv]
    have hm := cwTanh_mem_Ioo x
    nlinarith [hm.1, hm.2]

lemma cwArtanh_cwTanh (x : ℝ) : cwArtanh (cwTanh x) = x := by
  unfold cwArtanh cwTanh
  have h1 : 0 < Real.exp x := Real.exp_pos x
  have h2 : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hden : Real.exp x + Real.exp (-x) ≠ 0 := by linarith
  have hrat : (1 + (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))) /
      (1 - (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))) = Real.exp (2 * x) := by
    have hnum : 1 + (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) =
        2 * Real.exp x / (Real.exp x + Real.exp (-x)) := by field_simp [hden]; ring
    have hden' : 1 - (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) =
        2 * Real.exp (-x) / (Real.exp x + Real.exp (-x)) := by field_simp [hden]; ring
    rw [hnum, hden', div_div_div_cancel_right₀ hden,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), ← Real.exp_sub]
    congr 1; ring
  rw [hrat, Real.log_exp]; ring

lemma cwTanh_cwArtanh {m : ℝ} (hm : m ∈ Set.Ioo (-1 : ℝ) 1) : cwTanh (cwArtanh m) = m := by
  unfold cwTanh cwArtanh
  have h1 : 0 < 1 + m := by linarith [hm.1]
  have h2 : 0 < 1 - m := by linarith [hm.2]
  set r := (1 + m) / (1 - m)
  have hr : 0 < r := div_pos h1 h2
  have he1 : Real.exp ((1 / 2) * Real.log r) = Real.sqrt r := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]; congr 1; ring
  have he2 : Real.exp (-((1 / 2) * Real.log r)) = (Real.sqrt r)⁻¹ := by
    rw [Real.exp_neg, he1]
  rw [he1, he2]
  have hs_ne : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr)
  have hs_sq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  have hcalc : (Real.sqrt r - (Real.sqrt r)⁻¹) / (Real.sqrt r + (Real.sqrt r)⁻¹) =
      (r - 1) / (r + 1) := by
    rw [← mul_div_mul_right _ _ hs_ne, sub_mul, add_mul, hs_sq, inv_mul_cancel₀ hs_ne]
  rw [hcalc]
  dsimp only [r]
  have hne : 1 - m ≠ 0 := ne_of_gt h2
  field_simp [hne]; ring

lemma cwArtanh_iff_cwTanh {m x : ℝ} (hm : m ∈ Set.Ioo (-1 : ℝ) 1) :
    cwArtanh m = x ↔ m = cwTanh x :=
  ⟨fun h => by rw [← h, cwTanh_cwArtanh hm], fun h => by rw [h, cwArtanh_cwTanh]⟩

lemma hasDerivAt_cwArtanh {m : ℝ} (hm : m ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt cwArtanh (1 / (1 - m ^ 2)) m := by
  unfold cwArtanh
  have h1 : 0 < 1 + m := by linarith [hm.1]
  have h2 : 0 < 1 - m := by linarith [hm.2]
  have hnum : HasDerivAt (fun x : ℝ => 1 + x) 1 m := (hasDerivAt_id m).const_add 1
  have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) m :=
    ((hasDerivAt_id m).const_sub 1).congr_deriv (by ring)
  have hquot : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
      ((1 * (1 - m) - (1 + m) * (-1)) / (1 - m) ^ 2) m := hnum.div hden (ne_of_gt h2)
  have hlog : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)))
      (((1 + m) / (1 - m))⁻¹ * ((1 * (1 - m) - (1 + m) * (-1)) / (1 - m) ^ 2)) m := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_log (ne_of_gt (div_pos h1 h2))).comp m hquot
  refine (hlog.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  have h1ne : 1 + m ≠ 0 := ne_of_gt h1
  have h2ne : 1 - m ≠ 0 := ne_of_gt h2
  have hsq : 1 - m ^ 2 ≠ 0 := by nlinarith [hm.1, hm.2]
  field_simp [h1ne, h2ne, hsq]; ring

lemma hasDerivAt_binaryEntropyTerm {m : ℝ} (hm : m ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt binaryEntropyTerm (cwArtanh m) m := by
  unfold binaryEntropyTerm
  have h1 : 0 < (1 + m) / 2 := by linarith [hm.1]
  have h2 : 0 < (1 - m) / 2 := by linarith [hm.2]
  have hu : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) m :=
    ((hasDerivAt_id m).const_add 1).div_const 2
  have hv : HasDerivAt (fun x : ℝ => (1 - x) / 2) (-(1 / 2)) m :=
    (((hasDerivAt_id m).const_sub 1).div_const 2).congr_deriv (by norm_num)
  have hlu : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / 2)) (((1 + m) / 2)⁻¹ * (1 / 2)) m := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_log (ne_of_gt h1)).comp m hu
  have hlv : HasDerivAt (fun x : ℝ => Real.log ((1 - x) / 2)) (((1 - m) / 2)⁻¹ * (-(1 / 2))) m := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_log (ne_of_gt h2)).comp m hv
  have ht1 : HasDerivAt (fun x : ℝ => ((1 + x) / 2) * Real.log ((1 + x) / 2))
      ((1 / 2) * Real.log ((1 + m) / 2) + ((1 + m) / 2) * (((1 + m) / 2)⁻¹ * (1 / 2))) m := hu.mul hlu
  have ht2 : HasDerivAt (fun x : ℝ => ((1 - x) / 2) * Real.log ((1 - x) / 2))
      ((-(1 / 2)) * Real.log ((1 - m) / 2) + ((1 - m) / 2) * (((1 - m) / 2)⁻¹ * (-(1 / 2)))) m := hv.mul hlv
  refine (ht1.add ht2).congr_deriv ?_
  unfold cwArtanh
  have h2ne : 1 - m ≠ 0 := ne_of_gt (by linarith [hm.2])
  have hlog_div : Real.log ((1 + m) / (1 - m)) =
      Real.log ((1 + m) / 2) - Real.log ((1 - m) / 2) := by
    have : (1 + m) / (1 - m) = ((1 + m) / 2) / ((1 - m) / 2) := by field_simp [h2ne]
    rw [this, Real.log_div (ne_of_gt h1) (ne_of_gt h2)]
  rw [hlog_div]
  have h1h : (1 + m) / 2 ≠ 0 := ne_of_gt h1
  have h2h : (1 - m) / 2 ≠ 0 := ne_of_gt h2
  have hcancel1 : (1 + m) / 2 * (((1 + m) / 2)⁻¹ * (1 / 2)) = 1 / 2 := by field_simp [h1h]; exact div_self (ne_of_gt (by linarith [hm.1]))
  have hcancel2 : (1 - m) / 2 * (((1 - m) / 2)⁻¹ * (-(1 / 2))) = -(1 / 2) := by field_simp [h2h]
  linarith

lemma cwTanh_le_self {x : ℝ} (hx : 0 ≤ x) : cwTanh x ≤ x := by
  have hd : ∀ s : ℝ, HasDerivAt (fun y => y - cwTanh y) (cwTanh s ^ 2) s := fun s =>
    ((hasDerivAt_id s).sub (hasDerivAt_cwTanh s)).congr_deriv (by ring)
  have hmono : MonotoneOn (fun y => y - cwTanh y) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      fun s _ => by rw [(hd s).deriv]; exact sq_nonneg _
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [cwTanh_zero, sub_zero] at this
  linarith

lemma self_sub_cube_div_three_le_cwTanh {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ cwTanh x := by
  have hd : ∀ s : ℝ, HasDerivAt (fun y => cwTanh y - (y - y ^ 3 / 3))
      (s ^ 2 - cwTanh s ^ 2) s := fun s =>
    ((hasDerivAt_cwTanh s).sub ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 3))).congr_deriv
      (by ring)
  have hmono : MonotoneOn (fun y => cwTanh y - (y - y ^ 3 / 3)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      fun s hs => by
        rw [(hd s).deriv]
        have hs0 : 0 ≤ s := interior_subset hs
        nlinarith [cwTanh_le_self hs0, cwTanh_nonneg hs0]
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [cwTanh_zero] at this
  linarith

lemma cwTanh_le_self_sub_cube_div_seven {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cwTanh x ≤ x - x ^ 3 / 7 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun y => (y - y ^ 3 / 7) - cwTanh y)
      (cwTanh s ^ 2 - (3 / 7) * s ^ 2) s := fun s =>
    (((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 7)).sub (hasDerivAt_cwTanh s)).congr_deriv
      (by ring)
  have hmono : MonotoneOn (fun y => (y - y ^ 3 / 7) - cwTanh y) (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      fun s hs => by
        rw [(hd s).deriv]
        have hs0 : 0 ≤ s := (interior_subset hs).1
        have hs1 : s ≤ 1 := (interior_subset hs).2
        have hs3 : s ^ 3 ≤ s := by nlinarith [sq_nonneg s]
        have hlo : (2 / 3 : ℝ) * s ≤ cwTanh s := by
          linarith [self_sub_cube_div_three_le_cwTanh hs0]
        have hsq_lo : ((2 / 3 : ℝ) * s) ^ 2 ≤ cwTanh s ^ 2 := by nlinarith
        nlinarith
  have := hmono ⟨le_rfl, zero_le_one⟩ hx hx.1
  simp only [cwTanh_zero] at this
  linarith

lemma cwArtanh_bounds {m : ℝ} (hm : m ∈ Set.Ico (0 : ℝ) 1) :
    m + m ^ 3 / 3 ≤ cwArtanh m ∧
    cwArtanh m ≤ m + m ^ 3 / 3 + m ^ 5 / (5 * (1 - m ^ 2)) := by
  constructor
  · have hd : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt (fun y => cwArtanh y - (y + y ^ 3 / 3)) (s ^ 4 / (1 - s ^ 2)) s := fun s hs => by
      have ha := hasDerivAt_cwArtanh ⟨by linarith [hs.1], hs.2⟩
      refine (ha.sub ((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).div_const 3))).congr_deriv ?_
      have hne : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      field_simp [hne]; ring
    have hmono : MonotoneOn (fun y => cwArtanh y - (y + y ^ 3 / 3)) (Set.Icc 0 m) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 m)
        (fun s hs => (hd s ⟨hs.1, lt_of_le_of_lt hs.2 hm.2⟩).continuousAt.continuousWithinAt)
        (fun s hs => (hd s ⟨(interior_subset hs).1, lt_of_le_of_lt (interior_subset hs).2 hm.2⟩).differentiableAt.differentiableWithinAt)
        fun s hs => by
          have hs_mem := interior_subset hs
          rw [(hd s ⟨hs_mem.1, lt_of_le_of_lt hs_mem.2 hm.2⟩).deriv]
          have hpos : 0 < 1 - s ^ 2 := by nlinarith [hs_mem.1, lt_of_le_of_lt hs_mem.2 hm.2]
          positivity
    have := hmono ⟨le_rfl, hm.1⟩ ⟨hm.1, le_rfl⟩ hm.1
    simp [cwArtanh_zero] at this
    linarith
  · set c : ℝ := 1 / (1 - m ^ 2)
    have hden_m : 0 < 1 - m ^ 2 := by nlinarith [hm.1, hm.2]
    have hd : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt (fun y => (y + y ^ 3 / 3 + c * y ^ 5 / 5) - cwArtanh y)
          (c * s ^ 4 - s ^ 4 / (1 - s ^ 2)) s := fun s hs => by
      have ha := hasDerivAt_cwArtanh ⟨by linarith [hs.1], hs.2⟩
      have h3 := (hasDerivAt_pow 3 s).div_const 3
      have h5 := ((hasDerivAt_pow 5 s).const_mul c).div_const 5
      refine ((((hasDerivAt_id s).add h3).add h5).sub ha).congr_deriv ?_
      have hne : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      field_simp [hne]; ring
    have hmono : MonotoneOn (fun y => (y + y ^ 3 / 3 + c * y ^ 5 / 5) - cwArtanh y)
        (Set.Icc 0 m) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 m)
        (fun s hs => (hd s ⟨hs.1, lt_of_le_of_lt hs.2 hm.2⟩).continuousAt.continuousWithinAt)
        (fun s hs => (hd s ⟨(interior_subset hs).1, lt_of_le_of_lt (interior_subset hs).2 hm.2⟩).differentiableAt.differentiableWithinAt)
        fun s hs => by
          have hs_mem := interior_subset hs
          rw [(hd s ⟨hs_mem.1, lt_of_le_of_lt hs_mem.2 hm.2⟩).deriv]
          have hle_den : 1 - m ^ 2 ≤ 1 - s ^ 2 := by nlinarith [hs_mem.1, hs_mem.2]
          have hinv : 1 / (1 - s ^ 2) ≤ c := one_div_le_one_div_of_le hden_m hle_den
          calc c * s ^ 4 - s ^ 4 / (1 - s ^ 2)
              = (c - 1 / (1 - s ^ 2)) * s ^ 4 := by ring
            _ ≥ 0 := mul_nonneg (sub_nonneg.mpr hinv) (by positivity)
    have := hmono ⟨le_rfl, hm.1⟩ ⟨hm.1, le_rfl⟩ hm.1
    have hcm : c * m ^ 5 / 5 = m ^ 5 / (5 * (1 - m ^ 2)) := by dsimp only [c]; field_simp [ne_of_gt hden_m]
    simp [cwArtanh_zero] at this
    linarith

/-! ### 2. Theorem 1: Free Energy, Self-Consistency & Finite-`N` Partition Sandwich -/

theorem curie_weiss_free_energy_and_self_consistency {β J h : ℝ} (hβ : 0 < β) :
    (∀ m ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (curieWeissFreeEnergy β J h) (-J * m - h + β⁻¹ * cwArtanh m) m ∧
      HasDerivAt (fun x => -J * x - h + β⁻¹ * cwArtanh x) (-J + β⁻¹ / (1 - m ^ 2)) m ∧
      (-J * m - h + β⁻¹ * cwArtanh m = 0 ↔ m = cwTanh (β * (J * m + h)))) ∧
    (∀ {N : ℕ}, 0 < N →
      ∀ fMin : ℝ,
      (∀ k ∈ Finset.range (N + 1),
        fMin ≤ curieWeissFreeEnergy β J h ((2 * (k : ℝ) - (N : ℝ)) / (N : ℝ))) →
      curieWeissZ N β J h ≤ ((N + 1 : ℕ) : ℝ) * Real.exp (-β * (N : ℝ) * fMin)) ∧
    (∀ {N : ℕ}, 0 < N →
      ∀ k ∈ Finset.range (N + 1),
        ((N + 1 : ℕ) : ℝ)⁻¹ *
          Real.exp (-β * (N : ℝ) * curieWeissFreeEnergy β J h ((2 * (k : ℝ) - (N : ℝ)) / (N : ℝ))) ≤
        curieWeissZ N β J h) := by
  have hβne : β ≠ 0 := ne_of_gt hβ
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    refine ⟨?_, ?_, ?_⟩
    · unfold curieWeissFreeEnergy
      have h1 : HasDerivAt (fun x : ℝ => -(J / 2) * x ^ 2) (-J * m) m :=
        ((hasDerivAt_pow 2 m).const_mul (-(J / 2))).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ => h * x) h m := by
        simpa using (hasDerivAt_id m).const_mul h
      have h3 := (hasDerivAt_binaryEntropyTerm hm).const_mul β⁻¹
      exact ((h1.sub h2).add h3).congr_deriv (by ring)
    · have h1 : HasDerivAt (fun x : ℝ => -J * x - h) (-J) m := by
        simpa using ((hasDerivAt_id m).const_mul (-J)).sub_const h
      have h2 := (hasDerivAt_cwArtanh hm).const_mul β⁻¹
      exact (h1.add h2).congr_deriv (by ring)
    · rw [← cwArtanh_iff_cwTanh hm]
      constructor <;> intro heq
      · have h1 : β⁻¹ * cwArtanh m = J * m + h := by linarith
        have := congrArg (fun t => β * t) h1
        dsimp only at this
        rwa [← mul_assoc, mul_inv_cancel₀ hβne, one_mul] at this
      · have h1 : β⁻¹ * cwArtanh m = J * m + h := by
          rw [heq, ← mul_assoc, inv_mul_cancel₀ hβne, one_mul]
        linarith
  · intro N hN fMin hmin
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hterm_le : ∀ k ∈ Finset.range (N + 1),
        ((Nat.choose N k : ℕ) : ℝ) *
          Real.exp (β * (N : ℝ) *
            ((J / 2) * ((2 * (k : ℝ) - (N : ℝ)) / (N : ℝ)) ^ 2 +
              h * ((2 * (k : ℝ) - (N : ℝ)) / (N : ℝ)))) ≤
        Real.exp (-β * (N : ℝ) * fMin) := fun k hk => by
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      set p : ℝ := (k : ℝ) / (N : ℝ)
      set mk := (2 * (k : ℝ) - (N : ℝ)) / (N : ℝ)
      have hm_p : (1 + mk) / 2 = p := by dsimp only [p, mk]; field_simp [hNne]; ring
      have hm_q : (1 - mk) / 2 = 1 - p := by dsimp only [p, mk]; field_simp [hNne]; ring
      have hchoose_le : ((Nat.choose N k : ℕ) : ℝ) ≤
          Real.exp (-(N : ℝ) * binaryEntropyTerm mk) := by
        have hbinom : ((Nat.choose N k : ℕ) : ℝ) * p ^ k * (1 - p) ^ (N - k) ≤ 1 := by
          have hsum := add_pow p (1 - p) N
          rw [add_sub_cancel, one_pow] at hsum
          have hp0 : 0 ≤ p := by positivity
          have hp1 : 0 ≤ 1 - p := by
            have : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk_le
            dsimp only [p]; rw [sub_nonneg, div_le_one hNpos]; exact this
          have hsingle := Finset.single_le_sum
            (f := fun j => p ^ j * (1 - p) ^ (N - j) * ((Nat.choose N j : ℕ) : ℝ))
            (fun j _ => by positivity) hk
          linarith [show ((Nat.choose N k : ℕ) : ℝ) * p ^ k * (1 - p) ^ (N - k) =
            p ^ k * (1 - p) ^ (N - k) * ((Nat.choose N k : ℕ) : ℝ) by ring]
        unfold binaryEntropyTerm
        rw [hm_p, hm_q]
        by_cases hk0 : k = 0
        · subst hk0; simp [p]
        · by_cases hkN : k = N
          · subst hkN; simp [p, hNne]
          · have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) hNpos
            have hq_pos : 0 < 1 - p := by
              have : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (lt_of_le_of_ne hk_le hkN)
              dsimp only [p]; rw [sub_pos, div_lt_one hNpos]; exact this
            have hexp_eq : Real.exp ((N : ℝ) * (p * Real.log p + (1 - p) * Real.log (1 - p))) =
                p ^ k * (1 - p) ^ (N - k) := by
              have hNp : (N : ℝ) * p = (k : ℝ) := by dsimp only [p]; field_simp [hNne]
              have hNq : (N : ℝ) * (1 - p) = ((N - k : ℕ) : ℝ) := by
                rw [Nat.cast_sub hk_le]; dsimp only [p]; field_simp [hNne]
              rw [show (N : ℝ) * (p * Real.log p + (1 - p) * Real.log (1 - p)) =
                  (k : ℝ) * Real.log p + ((N - k : ℕ) : ℝ) * Real.log (1 - p) by
                    rw [← hNp, ← hNq]; ring,
                Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hp_pos k),
                ← Real.log_pow, Real.exp_log (pow_pos hq_pos (N - k))]
            have hprod_pos : 0 < p ^ k * (1 - p) ^ (N - k) := by positivity
            calc ((Nat.choose N k : ℕ) : ℝ)
                = ((Nat.choose N k : ℕ) : ℝ) * (p ^ k * (1 - p) ^ (N - k)) *
                    (p ^ k * (1 - p) ^ (N - k))⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hprod_pos), mul_one]
              _ ≤ 1 * (p ^ k * (1 - p) ^ (N - k))⁻¹ :=
                  mul_le_mul_of_nonneg_right (by linarith) (inv_pos.mpr hprod_pos).le
              _ = Real.exp (-(N : ℝ) * (p * Real.log p + (1 - p) * Real.log (1 - p))) := by
                  rw [one_mul, ← hexp_eq, ← Real.exp_neg]; congr 1; ring
      calc ((Nat.choose N k : ℕ) : ℝ) * Real.exp (β * (N : ℝ) * ((J / 2) * mk ^ 2 + h * mk))
          ≤ Real.exp (-(N : ℝ) * binaryEntropyTerm mk) *
              Real.exp (β * (N : ℝ) * ((J / 2) * mk ^ 2 + h * mk)) :=
            mul_le_mul_of_nonneg_right hchoose_le (Real.exp_pos _).le
        _ = Real.exp (-β * (N : ℝ) * curieWeissFreeEnergy β J h mk) := by
            rw [← Real.exp_add]; congr 1; unfold curieWeissFreeEnergy; field_simp [hβne]; ring
        _ ≤ Real.exp (-β * (N : ℝ) * fMin) := by
            refine Real.exp_le_exp.mpr ?_
            have := mul_le_mul_of_nonneg_left (hmin k hk) (by positivity : 0 ≤ β * (N : ℝ))
            linarith
    unfold curieWeissZ
    calc ∑ k ∈ Finset.range (N + 1), _
        ≤ ∑ _k ∈ Finset.range (N + 1), Real.exp (-β * (N : ℝ) * fMin) :=
          Finset.sum_le_sum hterm_le
      _ = ((N + 1 : ℕ) : ℝ) * Real.exp (-β * (N : ℝ) * fMin) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  · intro N hN k hk
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set mk := (2 * (k : ℝ) - (N : ℝ)) / (N : ℝ)
    have hchoose_ge : ((N + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-(N : ℝ) * binaryEntropyTerm mk) ≤
        ((Nat.choose N k : ℕ) : ℝ) := by
      by_cases hk0 : k = 0
      · subst hk0
        have hm0 : mk = -1 := by dsimp only [mk]; field_simp [hNne]; ring
        rw [hm0]; unfold binaryEntropyTerm; norm_num
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos N)
      · by_cases hkN : k = N
        · subst hkN
          have hm1 : mk = 1 := by dsimp only [mk]; field_simp [hNne]; ring
          rw [hm1]; unfold binaryEntropyTerm; norm_num
          exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
        · set p : ℝ := (k : ℝ) / (N : ℝ)
          have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) hNpos
          have hq_pos : 0 < 1 - p := by
            have : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (lt_of_le_of_ne hk_le hkN)
            dsimp only [p]; rw [sub_pos, div_lt_one hNpos]; exact this
          let term : ℕ → ℝ := fun j =>
            ((Nat.choose N j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (N - j)
          have hstep_id : ∀ j : ℕ, j < N →
              term (j + 1) * ((j + 1 : ℕ) : ℝ) - term j * ((j + 1 : ℕ) : ℝ) =
                ((Nat.choose N j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1)) *
                  (((N - j : ℕ) : ℝ) * p - ((j + 1 : ℕ) : ℝ) * (1 - p)) := fun j hj => by
            have hch : ((Nat.choose N (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
                ((Nat.choose N j : ℕ) : ℝ) * ((N - j : ℕ) : ℝ) := by
              exact_mod_cast Nat.choose_succ_right_eq N j
            have hNsub : N - j = (N - (j + 1)) + 1 := by omega
            have hp1' : (1 - p) ^ (N - j) = (1 - p) ^ (N - (j + 1)) * (1 - p) := by rw [hNsub, pow_succ]
            dsimp only [term]; rw [hp1', pow_succ]
            calc ((Nat.choose N (j + 1) : ℕ) : ℝ) * (p ^ j * p) * (1 - p) ^ (N - (j + 1)) *
                    ((j + 1 : ℕ) : ℝ) -
                  ((Nat.choose N j : ℕ) : ℝ) * p ^ j * ((1 - p) ^ (N - (j + 1)) * (1 - p)) *
                    ((j + 1 : ℕ) : ℝ)
                = (((Nat.choose N (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
                    (p ^ j * (1 - p) ^ (N - (j + 1)) * p) -
                  ((Nat.choose N j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1)) *
                    (((j + 1 : ℕ) : ℝ) * (1 - p)) := by ring
              _ = ((Nat.choose N j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1)) *
                    (((N - j : ℕ) : ℝ) * p - ((j + 1 : ℕ) : ℝ) * (1 - p)) := by rw [hch]; ring
          have hlin_sign : ∀ j : ℕ, j < N →
              ((N - j : ℕ) : ℝ) * p - ((j + 1 : ℕ) : ℝ) * (1 - p) =
                ((N + 1 : ℕ) : ℝ) * p - ((j + 1 : ℕ) : ℝ) := fun j hj => by
            rw [Nat.cast_sub hj.le]; push_cast; ring
          have hup : ∀ j : ℕ, j < k → term j ≤ term (j + 1) := fun j hj => by
            have hjN : j < N := lt_of_lt_of_le hj hk_le
            have hstep_pos : 0 ≤ ((N - j : ℕ) : ℝ) * p - ((j + 1 : ℕ) : ℝ) * (1 - p) := by
              rw [hlin_sign j hjN]; dsimp only [p]
              have : ((j + 1 : ℕ) : ℝ) * (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (k : ℝ) := by
                exact_mod_cast (show (j + 1) * N ≤ (N + 1) * k by nlinarith)
              rw [sub_nonneg, mul_div_assoc', le_div_iff₀ hNpos]; linarith
            have hdiff_nn : 0 ≤ term (j + 1) * ((j + 1 : ℕ) : ℝ) -
                term j * ((j + 1 : ℕ) : ℝ) := by
              rw [hstep_id j hjN]; exact mul_nonneg (by positivity) hstep_pos
            have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
            nlinarith
          have hdn : ∀ j : ℕ, k ≤ j → j < N → term (j + 1) ≤ term j := fun j hkj hjN => by
            have hstep_neg : ((N - j : ℕ) : ℝ) * p - ((j + 1 : ℕ) : ℝ) * (1 - p) ≤ 0 := by
              rw [hlin_sign j hjN]; dsimp only [p]
              have : ((N + 1 : ℕ) : ℝ) * (k : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (N : ℝ) := by
                exact_mod_cast (show (N + 1) * k ≤ (j + 1) * N by nlinarith)
              rw [sub_nonpos, mul_div_assoc', div_le_iff₀ hNpos]; linarith
            have hdiff_np : term (j + 1) * ((j + 1 : ℕ) : ℝ) -
                term j * ((j + 1 : ℕ) : ℝ) ≤ 0 := by
              rw [hstep_id j hjN]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hstep_neg
            have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
            nlinarith
          have hmode_le : ∀ j : ℕ, j ≤ N → term j ≤ term k := by
            intro j hj
            rcases le_or_gt j k with hjk | hkj
            · have hinc : ∀ d : ℕ, d ≤ k → term (k - d) ≤ term k := fun d => by
                induction d with
                | zero => intro _; simp
                | succ m ih =>
                  intro hm
                  have h1 := hup (k - (m + 1)) (by omega)
                  have heq : k - (m + 1) + 1 = k - m := by omega
                  rw [heq] at h1
                  exact h1.trans (ih (by omega))
              simpa [Nat.sub_sub_self hjk] using hinc (k - j) (Nat.sub_le k j)
            · have hdec : ∀ d : ℕ, k + d ≤ N → term (k + d) ≤ term k := fun d => by
                induction d with
                | zero => intro _; simp
                | succ m ih =>
                  intro hm
                  have h1 := hdn (k + m) (by omega) (by omega)
                  have heq : k + (m + 1) = k + m + 1 := by omega
                  rw [heq]; exact h1.trans (ih (by omega))
              simpa [Nat.add_sub_of_le hkj.le] using hdec (j - k) (by omega)
          have hsum_term : ∑ j ∈ Finset.range (N + 1), term j = 1 := by
            have := add_pow p (1 - p) N
            rw [add_sub_cancel, one_pow] at this
            rw [this]
            refine Finset.sum_congr rfl fun j _ => by dsimp only [term]; ring
          have hterm_ge : ((N + 1 : ℕ) : ℝ)⁻¹ ≤ term k := by
            have hle_sum : 1 ≤ ((N + 1 : ℕ) : ℝ) * term k := by
              calc (1 : ℝ) = ∑ j ∈ Finset.range (N + 1), term j := hsum_term.symm
                _ ≤ ∑ _j ∈ Finset.range (N + 1), term k :=
                    Finset.sum_le_sum fun j hj => hmode_le j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
                _ = ((N + 1 : ℕ) : ℝ) * term k := by simp [Finset.sum_const, nsmul_eq_mul]
            have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
            exact (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith)
          have hm_p : (1 + mk) / 2 = p := by dsimp only [p, mk]; field_simp [hNne]; ring
          have hm_q : (1 - mk) / 2 = 1 - p := by dsimp only [p, mk]; field_simp [hNne]; ring
          have hexp_eq : Real.exp ((N : ℝ) * binaryEntropyTerm mk) = p ^ k * (1 - p) ^ (N - k) := by
            unfold binaryEntropyTerm; rw [hm_p, hm_q]
            have hNp : (N : ℝ) * p = (k : ℝ) := by dsimp only [p]; field_simp [hNne]
            have hNq : (N : ℝ) * (1 - p) = ((N - k : ℕ) : ℝ) := by
              rw [Nat.cast_sub hk_le]; dsimp only [p]; field_simp [hNne]
            rw [show (N : ℝ) * (p * Real.log p + (1 - p) * Real.log (1 - p)) =
                (k : ℝ) * Real.log p + ((N - k : ℕ) : ℝ) * Real.log (1 - p) by
                  rw [← hNp, ← hNq]; ring,
              Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hp_pos k),
              ← Real.log_pow, Real.exp_log (pow_pos hq_pos (N - k))]
          have hprod_pos : 0 < p ^ k * (1 - p) ^ (N - k) := by positivity
          have hmul := mul_le_mul_of_nonneg_right hterm_ge (inv_pos.mpr hprod_pos).le
          have hl : ((N + 1 : ℕ) : ℝ)⁻¹ * (p ^ k * (1 - p) ^ (N - k))⁻¹ =
              ((N + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-(N : ℝ) * binaryEntropyTerm mk) := by
            rw [← hexp_eq, ← Real.exp_neg]; congr 2; ring
          have hr : term k * (p ^ k * (1 - p) ^ (N - k))⁻¹ = ((Nat.choose N k : ℕ) : ℝ) := by
            calc term k * (p ^ k * (1 - p) ^ (N - k))⁻¹
                = ((Nat.choose N k : ℕ) : ℝ) *
                    ((p ^ k * (1 - p) ^ (N - k)) * (p ^ k * (1 - p) ^ (N - k))⁻¹) := by
                  dsimp only [term]; ring
              _ = ((Nat.choose N k : ℕ) : ℝ) := by
                  rw [mul_inv_cancel₀ (ne_of_gt hprod_pos), mul_one]
          linarith
    have hsingle := Finset.single_le_sum
      (f := fun j => ((Nat.choose N j : ℕ) : ℝ) *
        Real.exp (β * (N : ℝ) *
          ((J / 2) * ((2 * (j : ℝ) - (N : ℝ)) / (N : ℝ)) ^ 2 +
            h * ((2 * (j : ℝ) - (N : ℝ)) / (N : ℝ)))))
      (fun j _ => by positivity) hk
    calc ((N + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-β * (N : ℝ) * curieWeissFreeEnergy β J h mk)
        = (((N + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-(N : ℝ) * binaryEntropyTerm mk)) *
            Real.exp (β * (N : ℝ) * ((J / 2) * mk ^ 2 + h * mk)) := by
          symm; rw [mul_assoc, ← Real.exp_add]; congr 2
          unfold curieWeissFreeEnergy; field_simp [hβne]; ring
      _ ≤ ((Nat.choose N k : ℕ) : ℝ) * Real.exp (β * (N : ℝ) * ((J / 2) * mk ^ 2 + h * mk)) :=
          mul_le_mul_of_nonneg_right hchoose_ge (Real.exp_pos _).le
      _ ≤ curieWeissZ N β J h := hsingle

/-! ### 3. Theorem 2: 2nd-Order Phase Transition, Landau Critical Exponents & Spinodal -/

set_option maxHeartbeats 600000 in
/-- Exact 2nd-order ferromagnetic phase transition, Landau exponents (`β = 1/2`, `δ = 3`, `γ = 1`),
and metastable hysteresis spinodal field `h_sp > 0`. -/
theorem curie_weiss_phase_transition_and_landau_exponents {β J : ℝ}
    (hβ : 0 < β) (hJ : 0 < J) :
    -- (1) Paramagnetic regime: β J ≤ 1 ⇒ strict global minimizer m* = 0 & unique fixed point
    (β * J ≤ 1 →
      (∀ m ∈ Set.Ioo (-1 : ℝ) 1, m ≠ 0 →
        curieWeissFreeEnergy β J 0 0 < curieWeissFreeEnergy β J 0 m) ∧
      (∀ m : ℝ, m = cwTanh (β * J * m) → m = 0)) ∧
    -- (2) Ferromagnetic regime: β J > 1 ⇒ unique positive m* ∈ (0, 1), symmetric minima,
    --     global lower energy than m = 0, AND exact Landau exponent β = 1/2 (amplitude √3)
    (1 < β * J →
      ∃ m_star ∈ Set.Ioo (0 : ℝ) 1,
        m_star = cwTanh (β * J * m_star) ∧
        (∀ m ∈ Set.Ioo (0 : ℝ) 1, m = cwTanh (β * J * m) → m = m_star) ∧
        (∀ m ∈ Set.Ioo (-1 : ℝ) 1, curieWeissFreeEnergy β J 0 m_star ≤ curieWeissFreeEnergy β J 0 m) ∧
        curieWeissFreeEnergy β J 0 (-m_star) = curieWeissFreeEnergy β J 0 m_star ∧
        curieWeissFreeEnergy β J 0 m_star < curieWeissFreeEnergy β J 0 0 ∧
        m_star ^ 2 ≤ 3 * (β * J - 1) ∧
        (β * J - 1 ≤ 1 / 4 →
          3 * (β * J - 1) / (1 + 36 * (β * J - 1) / 5) ≤ m_star ^ 2)) ∧
    -- (3) Exact critical point β J = 1: quartic Landau potential (f' = f'' = f''' = 0, f''''(0) = 2 β⁻¹)
    --     and exact critical isotherm exponent δ = 3 (h(m) ~ (β⁻¹/3) m³)
    (β * J = 1 →
      let f' : ℝ → ℝ := fun m => -J * m + β⁻¹ * cwArtanh m
      let f'' : ℝ → ℝ := fun m => -J + β⁻¹ / (1 - m ^ 2)
      let f''' : ℝ → ℝ := fun m => 2 * β⁻¹ * m / (1 - m ^ 2) ^ 2
      (f' 0 = 0 ∧ f'' 0 = 0 ∧ f''' 0 = 0 ∧
        HasDerivAt f''' (2 * β⁻¹) 0) ∧
      (∀ m ∈ Set.Ico (0 : ℝ) 1,
        (β⁻¹ / 3) * m ^ 3 ≤ β⁻¹ * cwArtanh m - J * m ∧
        β⁻¹ * cwArtanh m - J * m ≤ (β⁻¹ / 3) * m ^ 3 + β⁻¹ * m ^ 5 / (5 * (1 - m ^ 2)))) ∧
    -- (4) Exact Curie–Weiss susceptibility γ = 1 for β J < 1 (implicit derivative χ = β/(1 - βJ) = 1/(T - J))
    (β * J < 1 →
      ∀ (mFn : ℝ → ℝ) (χ : ℝ),
        mFn 0 = 0 → HasDerivAt mFn χ 0 →
        (∀ᶠ h in nhds (0 : ℝ), mFn h = cwTanh (β * (J * mFn h + h))) →
        χ = β / (1 - β * J) ∧ χ = 1 / (β⁻¹ - J)) ∧
    -- (5) Metastable hysteresis spinodal for β J > 1:
    --     strict bistability (two distinct strict local minima) for |h| < h_sp,
    --     unique stationary point in (-1, 1) for |h| > h_sp
    (1 < β * J →
      let m_sp : ℝ := Real.sqrt (1 - (β * J)⁻¹)
      let h_sp : ℝ := J * m_sp - β⁻¹ * cwArtanh m_sp
      m_sp ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < h_sp ∧
      (∀ h : ℝ, |h| < h_sp →
        ∃ m_neg ∈ Set.Ioo (-1 : ℝ) (-m_sp), ∃ m_pos ∈ Set.Ioo m_sp 1,
          (-J * m_neg - h + β⁻¹ * cwArtanh m_neg = 0 ∧
            0 < -J + β⁻¹ / (1 - m_neg ^ 2)) ∧
          (-J * m_pos - h + β⁻¹ * cwArtanh m_pos = 0 ∧
            0 < -J + β⁻¹ / (1 - m_pos ^ 2))) ∧
      (∀ h : ℝ, h_sp < |h| →
        ∀ m₁ ∈ Set.Ioo (-1 : ℝ) 1, ∀ m₂ ∈ Set.Ioo (-1 : ℝ) 1,
          -J * m₁ - h + β⁻¹ * cwArtanh m₁ = 0 →
          -J * m₂ - h + β⁻¹ * cwArtanh m₂ = 0 → m₁ = m₂)) := by
  have hβne : β ≠ 0 := ne_of_gt hβ
  have hderiv := (curie_weiss_free_energy_and_self_consistency (β := β) (J := J) (h := 0) hβ).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Paramagnetic regime β J ≤ 1
    intro hκ
    have hfp_zero : ∀ m : ℝ, m = cwTanh (β * J * m) → m = 0 := fun m hm => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have h1 : -m = cwTanh (β * J * (-m)) := by
          rw [mul_neg, cwTanh_neg, ← hm]
        have hpos' : 0 < -m := by linarith
        have hlt : cwTanh (β * J * (-m)) < β * J * (-m) := by
          have hd : ∀ s : ℝ, HasDerivAt (fun y => y - cwTanh y) (cwTanh s ^ 2) s := fun s =>
            ((hasDerivAt_id s).sub (hasDerivAt_cwTanh s)).congr_deriv (by ring)
          have hst : StrictMonoOn (fun y => y - cwTanh y) (Set.Ici 0) :=
            strictMonoOn_of_deriv_pos (convex_Ici 0)
              (fun s _ => (hd s).continuousAt.continuousWithinAt)
              fun s hs => by
                rw [(hd s).deriv]
                have hs_pos : 0 < s := by simpa only [interior_Ici] using hs
                exact pow_pos (cwTanh_pos hs_pos) 2
          have := hst (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by positivity))
            (by positivity : 0 < β * J * (-m))
          simp only [cwTanh_zero, sub_zero] at this
          linarith
        nlinarith
      · have hd : ∀ s : ℝ, HasDerivAt (fun y => y - cwTanh y) (cwTanh s ^ 2) s := fun s =>
          ((hasDerivAt_id s).sub (hasDerivAt_cwTanh s)).congr_deriv (by ring)
        have hst : StrictMonoOn (fun y => y - cwTanh y) (Set.Ici 0) :=
          strictMonoOn_of_deriv_pos (convex_Ici 0)
            (fun s _ => (hd s).continuousAt.continuousWithinAt)
            fun s hs => by
              rw [(hd s).deriv]
              have hs_pos : 0 < s := by simpa only [interior_Ici] using hs
              exact pow_pos (cwTanh_pos hs_pos) 2
        have hlt := hst (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by positivity))
          (by positivity : 0 < β * J * m)
        simp only [cwTanh_zero, sub_zero] at hlt
        nlinarith
    refine ⟨?_, hfp_zero⟩
    intro m hm hne
    have hf'_sign : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < -J * x + β⁻¹ * cwArtanh x := fun x hx => by
      have ha := (cwArtanh_bounds ⟨hx.1.le, hx.2⟩).1
      have hJ_le : J ≤ β⁻¹ := by
        have h1 := mul_le_mul_of_nonneg_left hκ (inv_pos.mpr hβ).le
        have h2 : β⁻¹ * (β * J) = J := by field_simp [hβne]
        linarith
      have hxpos : 0 < x := hx.1
      have hx3 : 0 < x ^ 3 / 3 := by positivity
      have hlt : x < cwArtanh x := by linarith
      have := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hβ)
      nlinarith
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hmem_pos : -m ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hm.1]⟩
      have hst : StrictMonoOn (curieWeissFreeEnergy β J 0) (Set.Icc 0 (-m)) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 (-m))
          (fun x hx => (hderiv x ⟨by linarith [hx.1], by linarith [hx.2, hmem_pos.2]⟩).1.continuousAt.continuousWithinAt)
          fun x hx => by
            rw [interior_Icc] at hx
            have hxm : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2, hmem_pos.2]⟩
            have hd := (hderiv x hxm).1
            simp only [sub_zero] at hd
            rw [hd.deriv]; exact hf'_sign x ⟨hx.1, by linarith [hx.2, hmem_pos.2]⟩
      have hlt := hst ⟨le_rfl, hmem_pos.1.le⟩ ⟨hmem_pos.1.le, le_rfl⟩ hmem_pos.1
      have heven : curieWeissFreeEnergy β J 0 (-m) = curieWeissFreeEnergy β J 0 m := by
        unfold curieWeissFreeEnergy; rw [binaryEntropyTerm_neg]; ring
      linarith
    · have hst : StrictMonoOn (curieWeissFreeEnergy β J 0) (Set.Icc 0 m) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 m)
          (fun x hx => (hderiv x ⟨by linarith [hx.1], by linarith [hx.2, hm.2]⟩).1.continuousAt.continuousWithinAt)
          fun x hx => by
            rw [interior_Icc] at hx
            have hxm : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2, hm.2]⟩
            have hd := (hderiv x hxm).1
            simp only [sub_zero] at hd
            rw [hd.deriv]; exact hf'_sign x ⟨hx.1, by linarith [hx.2, hm.2]⟩
      exact hst ⟨le_rfl, hpos.le⟩ ⟨hpos.le, le_rfl⟩ hpos
  · -- (2) Ferromagnetic regime β J > 1
    intro hκ
    set κ := β * J
    set g : ℝ → ℝ := fun m => cwTanh (κ * m) - m
    have hg_d : ∀ m : ℝ, HasDerivAt g (κ * (1 - cwTanh (κ * m) ^ 2) - 1) m := fun m => by
      have h1 : HasDerivAt (fun x : ℝ => κ * x) κ m := by
        simpa using (hasDerivAt_id m).const_mul κ
      have h2 := (hasDerivAt_cwTanh (κ * m)).comp m h1
      simpa only [Function.comp_def] using (h2.sub (hasDerivAt_id m)).congr_deriv (by ring)
    have hg'_anti : StrictAntiOn (fun m => κ * (1 - cwTanh (κ * m) ^ 2) - 1) (Set.Ici 0) := by
      intro a ha b hb hab
      have h1 : cwTanh (κ * a) < cwTanh (κ * b) :=
        cwTanh_strictMono (mul_lt_mul_of_pos_left hab (by linarith))
      have h2 : 0 ≤ cwTanh (κ * a) := cwTanh_nonneg (mul_nonneg (by linarith) ha)
      have hsq : cwTanh (κ * a) ^ 2 < cwTanh (κ * b) ^ 2 := by nlinarith
      nlinarith
    -- Existence of m* ∈ (0, 1) via IVT on [ε, 1]
    have hκ_sub : 0 < κ - 1 := by linarith
    have hκ_gt0 : 0 < κ := by linarith
    have hε_pos : 0 < (κ - 1) / (2 * κ ^ 3) := by positivity
    set ε : ℝ := min (1 / 2) (Real.sqrt ((κ - 1) / (2 * κ ^ 3)))
    have hε_gt : 0 < ε := lt_min (by norm_num) (Real.sqrt_pos.mpr hε_pos)
    have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hgε : 0 < g ε := by
      have hlo := self_sub_cube_div_three_le_cwTanh (mul_nonneg (by linarith : 0 ≤ κ) hε_gt.le)
      have hε_sq : ε ^ 2 ≤ (κ - 1) / (2 * κ ^ 3) := by
        have := min_le_right (1 / 2 : ℝ) (Real.sqrt ((κ - 1) / (2 * κ ^ 3)))
        calc ε ^ 2 ≤ (Real.sqrt ((κ - 1) / (2 * κ ^ 3))) ^ 2 :=
              pow_le_pow_left₀ hε_gt.le this 2
          _ = (κ - 1) / (2 * κ ^ 3) := Real.sq_sqrt hε_pos.le
      have hcub : κ ^ 3 * ε ^ 2 / 3 ≤ (κ - 1) / 6 := by
        have h1 := mul_le_mul_of_nonneg_left hε_sq (by positivity : 0 ≤ κ ^ 3)
        have hκne : κ ≠ 0 := by linarith
        have h2 : κ ^ 3 * ((κ - 1) / (2 * κ ^ 3)) = (κ - 1) / 2 := by field_simp [hκne]
        linarith
      dsimp only [g]
      nlinarith
    have hg1 : g 1 < 0 := by
      dsimp only [g]; linarith [(cwTanh_mem_Ioo (κ * 1)).2]
    have hcont_g : ContinuousOn g (Set.Icc ε 1) :=
      fun x _ => (hg_d x).continuousAt.continuousWithinAt
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g 1) (g ε) := ⟨hg1.le, hgε.le⟩
    obtain ⟨m_star, hm_mem, hm_eq0⟩ := intermediate_value_Icc' hε_lt1.le hcont_g h0_mem
    have hm_pos : 0 < m_star := lt_of_lt_of_le hε_gt hm_mem.1
    have hm_lt1 : m_star < 1 := lt_of_le_of_ne hm_mem.2 (fun heq => by rw [heq] at hm_eq0; linarith)
    have hfix : m_star = cwTanh (κ * m_star) := by dsimp only [g] at hm_eq0; linarith
    -- Sign of g: g(m) > 0 on (0, m*) and g(m) < 0 on (m*, 1) via strict concavity of g on [0, ∞)
    have hg_sign : (∀ m ∈ Set.Ioo (0 : ℝ) m_star, 0 < g m) ∧
        (∀ m ∈ Set.Ioo m_star 1, g m < 0) := by
      have hg_pos_all : ∀ m ∈ Set.Ioo (0 : ℝ) m_star, 0 < g m := fun m hm => by
        by_contra hnp; push_neg at hnp
        have hslope1 := exists_hasDerivAt_eq_slope g (fun x => κ * (1 - cwTanh (κ * x) ^ 2) - 1)
          hm.1 (fun x _ => (hg_d x).continuousAt.continuousWithinAt) (fun x _ => hg_d x)
        have hslope2 := exists_hasDerivAt_eq_slope g (fun x => κ * (1 - cwTanh (κ * x) ^ 2) - 1)
          hm.2 (fun x _ => (hg_d x).continuousAt.continuousWithinAt) (fun x _ => hg_d x)
        obtain ⟨c1, hc1, hs1⟩ := hslope1
        obtain ⟨c2, hc2, hs2⟩ := hslope2
        have hg0 : g 0 = 0 := by simp [g, cwTanh_zero]
        have hs1_np : κ * (1 - cwTanh (κ * c1) ^ 2) - 1 ≤ 0 := by
          have : κ * (1 - cwTanh (κ * c1) ^ 2) - 1 = (g m - g 0) / (m - 0) := hs1
          rw [this, hg0, sub_zero, sub_zero]; exact div_nonpos_of_nonpos_of_nonneg hnp hm.1.le
        have hs2_nn : 0 ≤ κ * (1 - cwTanh (κ * c2) ^ 2) - 1 := by
          have : κ * (1 - cwTanh (κ * c2) ^ 2) - 1 = (g m_star - g m) / (m_star - m) := hs2
          rw [this, hm_eq0, zero_sub]
          exact div_nonneg (by linarith) (by linarith [hm.2])
        have hlt_c := hg'_anti (le_of_lt hc1.1) (le_of_lt (hc1.1.trans (hc1.2.trans hc2.1)))
          (hc1.2.trans hc2.1)
        linarith
      have hg_neg_all : ∀ m ∈ Set.Ioo m_star 1, g m < 0 := fun m hm => by
        by_contra hnn; push_neg at hnn
        have hslope1 := exists_hasDerivAt_eq_slope g (fun x => κ * (1 - cwTanh (κ * x) ^ 2) - 1)
          hm_pos (fun x _ => (hg_d x).continuousAt.continuousWithinAt) (fun x _ => hg_d x)
        have hslope2 := exists_hasDerivAt_eq_slope g (fun x => κ * (1 - cwTanh (κ * x) ^ 2) - 1)
          hm.1 (fun x _ => (hg_d x).continuousAt.continuousWithinAt) (fun x _ => hg_d x)
        obtain ⟨c1, hc1, hs1⟩ := hslope1
        obtain ⟨c2, hc2, hs2⟩ := hslope2
        have hg0 : g 0 = 0 := by simp [g, cwTanh_zero]
        have hs1_eq : κ * (1 - cwTanh (κ * c1) ^ 2) - 1 = 0 := by
          have : κ * (1 - cwTanh (κ * c1) ^ 2) - 1 = (g m_star - g 0) / (m_star - 0) := hs1
          rw [this, hg0, hm_eq0, sub_self, zero_div]
        have hs2_nn : 0 ≤ κ * (1 - cwTanh (κ * c2) ^ 2) - 1 := by
          have : κ * (1 - cwTanh (κ * c2) ^ 2) - 1 = (g m - g m_star) / (m - m_star) := hs2
          rw [this, hm_eq0, sub_zero]
          exact div_nonneg hnn (by linarith [hm.1])
        have hlt_c := hg'_anti (le_of_lt hc1.1) (le_of_lt (hc1.1.trans (hc1.2.trans hc2.1)))
          (hc1.2.trans hc2.1)
        linarith
      exact ⟨hg_pos_all, hg_neg_all⟩
    have huniq : ∀ m ∈ Set.Ioo (0 : ℝ) 1, m = cwTanh (κ * m) → m = m_star := fun m hm hfm => by
      have hgm : g m = 0 := by dsimp only [g]; linarith
      rcases lt_trichotomy m m_star with hlt | heq | hgt
      · linarith [hg_sign.1 m ⟨hm.1, hlt⟩]
      · exact heq
      · linarith [hg_sign.2 m ⟨hgt, hm.2⟩]
    -- Free-energy derivative sign matches -g(m) on (0, 1)
    have hf'_neg : ∀ x ∈ Set.Ioo (0 : ℝ) m_star, -J * x + β⁻¹ * cwArtanh x < 0 := fun x hx => by
      have hg_x := hg_sign.1 x hx
      have hlt_art : κ * x > cwArtanh x := by
        have := cwArtanh_cwTanh (κ * x)
        have hmono_a : StrictMonoOn cwArtanh (Set.Ioo (-1) 1) :=
          strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1)
            (fun y hy => (hasDerivAt_cwArtanh hy).continuousAt.continuousWithinAt)
            fun y hy => by
              rw [interior_Ioo] at hy; rw [(hasDerivAt_cwArtanh hy).deriv]
              have : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
              positivity
        have hx_in : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2, hm_lt1]⟩
        have h1 := hmono_a hx_in (cwTanh_mem_Ioo (κ * x)) (by dsimp only [g] at hg_x; linarith)
        rwa [cwArtanh_cwTanh] at h1
      have hmul := mul_lt_mul_of_pos_left hlt_art (inv_pos.mpr hβ)
      have hc : β⁻¹ * (κ * x) = J * x := by dsimp only [κ]; field_simp [hβne]
      linarith
    have hf'_pos : ∀ x ∈ Set.Ioo m_star 1, 0 < -J * x + β⁻¹ * cwArtanh x := fun x hx => by
      have hg_x := hg_sign.2 x hx
      have hgt_art : cwArtanh x > κ * x := by
        have hmono_a : StrictMonoOn cwArtanh (Set.Ioo (-1) 1) :=
          strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1)
            (fun y hy => (hasDerivAt_cwArtanh hy).continuousAt.continuousWithinAt)
            fun y hy => by
              rw [interior_Ioo] at hy; rw [(hasDerivAt_cwArtanh hy).deriv]
              have : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
              positivity
        have h1 := hmono_a (cwTanh_mem_Ioo (κ * x))
          ⟨by linarith [hm_pos, hx.1], hx.2⟩ (by dsimp only [g] at hg_x; linarith)
        rwa [cwArtanh_cwTanh] at h1
      have hmul := mul_lt_mul_of_pos_left hgt_art (inv_pos.mpr hβ)
      have hc : β⁻¹ * (κ * x) = J * x := by dsimp only [κ]; field_simp [hβne]
      linarith
    have hanti_L : StrictAntiOn (curieWeissFreeEnergy β J 0) (Set.Icc 0 m_star) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 m_star)
        (fun x hx => (hderiv x ⟨by linarith [hx.1], by linarith [hx.2, hm_lt1]⟩).1.continuousAt.continuousWithinAt)
        fun x hx => by
          rw [interior_Icc] at hx
          have hd := (hderiv x ⟨by linarith [hx.1], by linarith [hx.2, hm_lt1]⟩).1
          simp only [sub_zero] at hd; rw [hd.deriv]; exact hf'_neg x hx
    have hmin_pos : ∀ m ∈ Set.Ico (0 : ℝ) 1,
        curieWeissFreeEnergy β J 0 m_star ≤ curieWeissFreeEnergy β J 0 m := fun m hm => by
      rcases le_or_gt m m_star with hle | hgt
      · exact hanti_L.antitoneOn ⟨hm.1, hle⟩ ⟨hm_pos.le, le_rfl⟩ hle
      · have hsub : StrictMonoOn (curieWeissFreeEnergy β J 0) (Set.Icc m_star m) :=
          strictMonoOn_of_deriv_pos (convex_Icc m_star m)
            (fun x hx => (hderiv x ⟨by linarith [hm_pos, hx.1], by linarith [hx.2, hm.2]⟩).1.continuousAt.continuousWithinAt)
            fun x hx => by
              rw [interior_Icc] at hx
              have hd := (hderiv x ⟨by linarith [hm_pos, hx.1], by linarith [hx.2, hm.2]⟩).1
              simp only [sub_zero] at hd; rw [hd.deriv]; exact hf'_pos x ⟨hx.1, by linarith [hx.2, hm.2]⟩
        exact hsub.monotoneOn ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
    have heven : ∀ m : ℝ, curieWeissFreeEnergy β J 0 (-m) = curieWeissFreeEnergy β J 0 m := fun m => by
      unfold curieWeissFreeEnergy; rw [binaryEntropyTerm_neg]; ring
    have hart : cwArtanh m_star = κ * m_star := (cwArtanh_iff_cwTanh ⟨by linarith, hm_lt1⟩).mpr hfix
    have hbd := cwArtanh_bounds ⟨hm_pos.le, hm_lt1⟩
    have hup : m_star ^ 2 ≤ 3 * (κ - 1) := by nlinarith [hbd.1, hart, hm_pos]
    have hlo : κ - 1 ≤ 1 / 4 → 3 * (κ - 1) / (1 + 36 * (κ - 1) / 5) ≤ m_star ^ 2 := fun ht => by
      have hden : 1 / 4 ≤ 1 - m_star ^ 2 := by nlinarith
      have hm5 : m_star ^ 5 / (5 * (1 - m_star ^ 2)) ≤ (4 / 5) * m_star ^ 5 := by
        rw [div_le_iff₀ (by linarith : 0 < 5 * (1 - m_star ^ 2))]
        nlinarith [pow_nonneg hm_pos.le 5]
      have h53 : (4 / 5) * m_star ^ 5 ≤ (12 * (κ - 1) / 5) * m_star ^ 3 := by
        have h1 : m_star ^ 5 = m_star ^ 2 * m_star ^ 3 := by ring
        rw [h1]; nlinarith [pow_nonneg hm_pos.le 3]
      have hineq : (κ - 1) * m_star ≤ (1 / 3 + 12 * (κ - 1) / 5) * m_star ^ 3 := by
        nlinarith [hbd.2, hart, hm_pos]
      have hsq_ge : (κ - 1) ≤ (1 / 3 + 12 * (κ - 1) / 5) * m_star ^ 2 := by nlinarith [hm_pos]
      rw [div_le_iff₀ (by linarith : 0 < 1 + 36 * (κ - 1) / 5)]
      linarith
    refine ⟨m_star, ⟨hm_pos, hm_lt1⟩, hfix, huniq, fun m hm => ?_, heven m_star,
      hanti_L ⟨le_rfl, hm_pos.le⟩ ⟨hm_pos.le, le_rfl⟩ hm_pos, hup, hlo⟩
    rcases le_or_gt 0 m with hnn | hneg
    · exact hmin_pos m ⟨hnn, hm.2⟩
    · rw [← heven m]; exact hmin_pos (-m) ⟨by linarith, by linarith [hm.1]⟩
  · -- (3) Critical point β J = 1: quartic Landau potential & δ = 3 isotherm
    intro hκ f' f'' f'''
    have hJeq : J = β⁻¹ := by
      have h1 := congrArg (fun x => β⁻¹ * x) hκ
      dsimp only at h1
      rw [← mul_assoc, inv_mul_cancel₀ hβne, one_mul, mul_one] at h1
      exact h1
    refine ⟨⟨by simp [f', cwArtanh_zero], by simp [f'', hJeq], by simp [f'''], ?_⟩, ?_⟩
    · have hnum : HasDerivAt (fun m : ℝ => 2 * β⁻¹ * m) (2 * β⁻¹) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * β⁻¹)
      have hden : HasDerivAt (fun m : ℝ => (1 - m ^ 2) ^ 2) 0 0 := by
        have h1 : HasDerivAt (fun m : ℝ => 1 - m ^ 2) 0 0 := by
          simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_sub 1)
        simpa using h1.pow 2
      exact (hnum.div hden (by norm_num)).congr_deriv (by norm_num)
    · intro m hm
      have hb := cwArtanh_bounds hm
      rw [hJeq]
      constructor
      · have := mul_le_mul_of_nonneg_left hb.1 (inv_pos.mpr hβ).le; linarith
      · have h1 := mul_le_mul_of_nonneg_left hb.2 (inv_pos.mpr hβ).le
        have h2 : β⁻¹ * (m ^ 5 / (5 * (1 - m ^ 2))) = β⁻¹ * m ^ 5 / (5 * (1 - m ^ 2)) := by ring
        linarith
  · -- (4) Curie–Weiss susceptibility γ = 1 for β J < 1
    intro hκ mFn χ hm0 hd hfp
    have h1 : HasDerivAt (fun h : ℝ => β * (J * mFn h + h)) (β * (J * χ + 1)) 0 :=
      (((hd.const_mul J).add (hasDerivAt_id 0)).const_mul β).congr_deriv (by ring)
    have h2 : HasDerivAt (fun h : ℝ => cwTanh (β * (J * mFn h + h))) (β * (J * χ + 1)) 0 := by
      have hcomp : HasDerivAt (fun h : ℝ => cwTanh (β * (J * mFn h + h)))
          ((1 - cwTanh (β * (J * mFn 0 + 0)) ^ 2) * (β * (J * χ + 1))) 0 := by
        simpa only [Function.comp_def] using (hasDerivAt_cwTanh (β * (J * mFn 0 + 0))).comp 0 h1
      refine hcomp.congr_deriv ?_
      rw [hm0, mul_zero, add_zero, mul_zero, cwTanh_zero]; ring
    have hdeq : χ = β * (J * χ + 1) := hd.unique (h2.congr_of_eventuallyEq hfp)
    have hden_ne : 1 - β * J ≠ 0 := by linarith
    have hχ1 : χ = β / (1 - β * J) := by
      rw [eq_div_iff hden_ne]; linarith
    refine ⟨hχ1, ?_⟩
    rw [hχ1]
    have hden2 : β⁻¹ - J ≠ 0 := by
      have : β * (β⁻¹ - J) = 1 - β * J := by field_simp [hβne]
      intro hz; rw [hz, mul_zero] at this; linarith
    field_simp [hβne, hden_ne, hden2]
  · -- (5) Metastable hysteresis spinodal for β J > 1
    intro hκ m_sp h_sp
    have hm_sq : m_sp ^ 2 = 1 - (β * J)⁻¹ := Real.sq_sqrt (by
      have : (β * J)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hκ; linarith)
    have hm_pos : 0 < m_sp := Real.sqrt_pos.mpr (by
      have : (β * J)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hκ; linarith)
    have hm_lt1 : m_sp < 1 := by
      have : 0 < (β * J)⁻¹ := by positivity
      nlinarith [sq_nonneg m_sp]
    -- ψ(m) = β⁻¹ artanh m - J m has ψ'(m) = -J + β⁻¹ / (1 - m²), zero at ±m_sp
    set ψ : ℝ → ℝ := fun m => β⁻¹ * cwArtanh m - J * m
    have hψ_d : ∀ m ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt ψ (-J + β⁻¹ / (1 - m ^ 2)) m := fun m hm =>
      (((hasDerivAt_cwArtanh hm).const_mul β⁻¹).sub
        (by simpa using (hasDerivAt_id m).const_mul J)).congr_deriv (by ring)
    have hψ'_pos : ∀ m ∈ Set.Ioo (-1 : ℝ) 1, m_sp < |m| → 0 < -J + β⁻¹ / (1 - m ^ 2) := fun m hm habs => by
      have hm2 : m_sp ^ 2 < m ^ 2 := by
        rw [← sq_abs m]; exact pow_lt_pow_left₀ habs hm_pos.le (by norm_num)
      have h1m : 0 < 1 - m ^ 2 := by nlinarith [hm.1, hm.2]
      have hlt : 1 - m ^ 2 < (β * J)⁻¹ := by linarith [hm_sq]
      have : J < β⁻¹ / (1 - m ^ 2) := by
        rw [lt_div_iff₀ h1m]
        have := mul_lt_mul_of_pos_left hlt (by positivity : 0 < β * J)
        have hc : β * J * (β * J)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
        have h2 : J * (1 - m ^ 2) < β⁻¹ := by
          have h0 := mul_lt_mul_of_pos_left (show β * J * (1 - m ^ 2) < 1 by linarith) (inv_pos.mpr hβ)
          have hhc : β⁻¹ * (β * J * (1 - m ^ 2)) = J * (1 - m ^ 2) := by field_simp [hβne]
          linarith
        linarith
      linarith
    have hψ'_neg : ∀ m ∈ Set.Ioo (-m_sp) m_sp, -J + β⁻¹ / (1 - m ^ 2) < 0 := fun m hm => by
      have hm2 : m ^ 2 < m_sp ^ 2 := by nlinarith [hm.1, hm.2]
      have h1m : 0 < 1 - m ^ 2 := by nlinarith [hm.1, hm.2, hm_lt1]
      have hgt : (β * J)⁻¹ < 1 - m ^ 2 := by linarith [hm_sq]
      have h2 : β⁻¹ < J * (1 - m ^ 2) := by
        have h1 := mul_lt_mul_of_pos_left hgt (by positivity : 0 < β * J)
        rw [mul_inv_cancel₀ (by positivity)] at h1
        have h3 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hβ)
        have hhc : β⁻¹ * (β * J * (1 - m ^ 2)) = J * (1 - m ^ 2) := by field_simp [hβne]
        linarith
      have : β⁻¹ / (1 - m ^ 2) < J := (div_lt_iff₀ h1m).mpr h2
      linarith
    have hhsp_pos : 0 < h_sp := by
      have hanti : StrictAntiOn ψ (Set.Icc 0 m_sp) :=
        strictAntiOn_of_deriv_neg (convex_Icc 0 m_sp)
          (fun x hx => (hψ_d x ⟨by linarith [hx.1], by linarith [hx.2, hm_lt1]⟩).continuousAt.continuousWithinAt)
          fun x hx => by
            rw [interior_Icc] at hx
            rw [(hψ_d x ⟨by linarith [hx.1], by linarith [hx.2, hm_lt1]⟩).deriv]
            exact hψ'_neg x ⟨by linarith [hx.1], hx.2⟩
      have hlt := hanti ⟨le_rfl, hm_pos.le⟩ ⟨hm_pos.le, le_rfl⟩ hm_pos
      have h0 : ψ 0 = 0 := by simp [ψ, cwArtanh_zero]
      -- WAIT! h_sp = -ψ(m_sp) = J * m_sp - β⁻¹ * artanh m_sp > 0!!
      exact by linarith
    have hψ_neg : ∀ m : ℝ, ψ (-m) = -ψ m := fun m => by
      dsimp only [ψ]; rw [cwArtanh_neg]; ring
    have hψ_strictMono_R : StrictMonoOn ψ (Set.Ico m_sp 1) :=
      strictMonoOn_of_deriv_pos (convex_Ico m_sp 1)
        (fun x hx => (hψ_d x ⟨by linarith [hm_pos, hx.1], hx.2⟩).continuousAt.continuousWithinAt)
        fun x hx => by
          rw [interior_Ico] at hx
          rw [(hψ_d x ⟨by linarith [hm_pos, hx.1], hx.2⟩).deriv]
          refine hψ'_pos x ⟨by linarith [hm_pos, hx.1], hx.2⟩ ?_
          rw [abs_of_pos (by linarith [hm_pos, hx.1])]; exact hx.1
    have hψ_strictMono_L : StrictMonoOn ψ (Set.Ioc (-1) (-m_sp)) :=
      strictMonoOn_of_deriv_pos (convex_Ioc (-1) (-m_sp))
        (fun x hx => (hψ_d x ⟨hx.1, by linarith [hm_pos, hx.2]⟩).continuousAt.continuousWithinAt)
        fun x hx => by
          rw [interior_Ioc] at hx
          rw [(hψ_d x ⟨hx.1, by linarith [hm_pos, hx.2]⟩).deriv]
          refine hψ'_pos x ⟨hx.1, by linarith [hm_pos, hx.2]⟩ ?_
          rw [abs_of_neg (by linarith [hm_pos, hx.2])]; linarith [hx.2]
    have hψ_strictAnti_M : StrictAntiOn ψ (Set.Icc (-m_sp) m_sp) :=
      strictAntiOn_of_deriv_neg (convex_Icc (-m_sp) m_sp)
        (fun x hx => (hψ_d x ⟨by linarith [hm_lt1, hx.1], by linarith [hm_lt1, hx.2]⟩).continuousAt.continuousWithinAt)
        fun x hx => by
          rw [interior_Icc] at hx
          rw [(hψ_d x ⟨by linarith [hm_lt1, hx.1], by linarith [hm_lt1, hx.2]⟩).deriv]
          exact hψ'_neg x hx
    have hψ_unb : ∀ M : ℝ, ∃ b ∈ Set.Ioo m_sp 1, M < ψ b := fun M => by
      set u : ℝ := max (β * (J + |M| + 1)) (cwArtanh m_sp + 1)
      set b : ℝ := cwTanh u
      have hb_mem := cwTanh_mem_Ioo u
      have hb_gt : m_sp < b := by
        have hlt : cwArtanh m_sp < u := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        calc m_sp = cwTanh (cwArtanh m_sp) := (cwTanh_cwArtanh ⟨by linarith, hm_lt1⟩).symm
          _ < cwTanh u := cwTanh_strictMono hlt
      have hψb : M < ψ b := by
        dsimp only [ψ, b]
        rw [cwArtanh_cwTanh]
        have hu1 : β * (J + |M| + 1) ≤ u := le_max_left _ _
        have h1 : J + |M| + 1 ≤ β⁻¹ * u := by
          have h0 := mul_le_mul_of_nonneg_left hu1 (inv_pos.mpr hβ).le
          have hhc : β⁻¹ * (β * (J + |M| + 1)) = J + |M| + 1 := by field_simp [hβne]
          linarith
        have hJb : J * cwTanh u ≤ J := by nlinarith [(cwTanh_mem_Ioo u).2]
        linarith [le_abs_self M]
      exact ⟨b, ⟨hb_gt, hb_mem.2⟩, hψb⟩
    refine ⟨⟨hm_pos, hm_lt1⟩, hhsp_pos, ?_, ?_⟩
    · intro h hh
      obtain ⟨b, hb_mem, hψb⟩ := hψ_unb (|h| + 1)
      have hψ_msp : ψ m_sp = -h_sp := by dsimp only [ψ, h_sp]; ring
      have hψ_neg_msp : ψ (-m_sp) = h_sp := by rw [hψ_neg, hψ_msp, neg_neg]
      have hψ_neg_b : ψ (-b) < -(|h| + 1) := by rw [hψ_neg]; linarith
      have hh_lo : -h_sp < h := by linarith [(abs_lt.mp hh).1]
      have hh_hi : h < h_sp := (abs_lt.mp hh).2
      have hcont_R : ContinuousOn ψ (Set.Icc m_sp b) :=
        fun x hx => (hψ_d x ⟨by linarith [hm_pos, hx.1], lt_of_le_of_lt hx.2 hb_mem.2⟩).continuousAt.continuousWithinAt
      have hcont_L : ContinuousOn ψ (Set.Icc (-b) (-m_sp)) :=
        fun x hx => (hψ_d x ⟨by linarith [hx.1, hb_mem.2], by linarith [hm_pos, hx.2]⟩).continuousAt.continuousWithinAt
      have hmemR : h ∈ Set.Icc (ψ m_sp) (ψ b) :=
        ⟨by linarith [hψ_msp], by linarith [le_abs_self h]⟩
      have hmemL : h ∈ Set.Icc (ψ (-b)) (ψ (-m_sp)) :=
        ⟨by linarith [neg_abs_le h], by linarith [hψ_neg_msp]⟩
      obtain ⟨m_pos, hmp_mem, hmp_eq⟩ := intermediate_value_Icc hb_mem.1.le hcont_R hmemR
      obtain ⟨m_neg, hmn_mem, hmn_eq⟩ := intermediate_value_Icc (by linarith [hb_mem.1] : -b ≤ -m_sp)
        hcont_L hmemL
      have hmp_gt : m_sp < m_pos := lt_of_le_of_ne hmp_mem.1 fun heq => by
        rw [← heq, hψ_msp] at hmp_eq; linarith
      have hmp_lt : m_pos < 1 := lt_of_le_of_lt hmp_mem.2 hb_mem.2
      have hmn_gt : -1 < m_neg := lt_of_lt_of_le (by linarith [hb_mem.2]) hmn_mem.1
      have hmn_lt : m_neg < -m_sp := lt_of_le_of_ne hmn_mem.2 fun heq => by
        rw [heq, hψ_neg_msp] at hmn_eq; linarith
      refine ⟨m_neg, ⟨hmn_gt, hmn_lt⟩, m_pos, ⟨hmp_gt, hmp_lt⟩,
        ⟨by dsimp only [ψ] at hmn_eq; linarith,
          hψ'_pos m_neg ⟨hmn_gt, by linarith⟩ (by rw [abs_of_neg (by linarith)]; linarith)⟩,
        ⟨by dsimp only [ψ] at hmp_eq; linarith,
          hψ'_pos m_pos ⟨by linarith, hmp_lt⟩ (by rw [abs_of_pos (by linarith)]; exact hmp_gt)⟩⟩
    · intro h hh m₁ hm₁ m₂ hm₂ h1 h2
      have hψ1 : ψ m₁ = h := by dsimp only [ψ]; linarith
      have hψ2 : ψ m₂ = h := by dsimp only [ψ]; linarith
      have hψ_msp : ψ m_sp = -h_sp := by dsimp only [ψ, h_sp]; ring
      have hψ_neg_msp : ψ (-m_sp) = h_sp := by rw [hψ_neg, hψ_msp, neg_neg]
      rcases lt_or_gt_of_ne (show h ≠ 0 by intro hz; rw [hz, abs_zero] at hh; linarith) with hneg | hpos
      · have hh_lt : h < -h_sp := by rw [abs_of_neg hneg] at hh; linarith
        have hloc : ∀ m ∈ Set.Ioo (-1 : ℝ) 1, ψ m = h → m < -m_sp := fun m hm hψm => by
          by_contra hge; push_neg at hge
          rcases le_or_gt m m_sp with hmid | hrt
          · have := hψ_strictAnti_M.antitoneOn ⟨hge, hmid⟩ ⟨by linarith, le_rfl⟩ hmid
            linarith
          · have := hψ_strictMono_R.monotoneOn ⟨le_rfl, hm_lt1⟩ ⟨hrt.le, hm.2⟩ hrt.le
            linarith
        exact hψ_strictMono_L.injOn ⟨hm₁.1, (hloc m₁ hm₁ hψ1).le⟩ ⟨hm₂.1, (hloc m₂ hm₂ hψ2).le⟩
          (by rw [hψ1, hψ2])
      · have hh_gt : h_sp < h := by rwa [abs_of_pos hpos] at hh
        have hloc : ∀ m ∈ Set.Ioo (-1 : ℝ) 1, ψ m = h → m_sp < m := fun m hm hψm => by
          by_contra hle; push_neg at hle
          rcases le_or_gt m (-m_sp) with hlt | hmid
          · have := hψ_strictMono_L.monotoneOn ⟨hm.1, hlt⟩ ⟨by linarith, le_rfl⟩ hlt
            linarith
          · have := hψ_strictAnti_M.antitoneOn ⟨le_rfl, by linarith⟩ ⟨hmid.le, hle⟩ hmid.le
            linarith
        exact hψ_strictMono_R.injOn ⟨(hloc m₁ hm₁ hψ1).le, hm₁.2⟩ ⟨(hloc m₂ hm₂ hψ2).le, hm₂.2⟩
          (by rw [hψ1, hψ2])

/-! ### 4. Theorem 3: Glauber Mean-Field ODE Trichotomy & Critical Slowing Down -/

/-- Exact Glauber mean-field ODE `m'(t) = -m(t) + tanh(κ * m(t))` dynamical trichotomy:
1. Subcritical (`0 ≤ κ < 1`): exponential relaxation `m(t) ≤ m₀ exp(-(1 - κ) t)` (all `t ≥ 0`).
2. Critical (`κ = 1`, `0 < m(t) ≤ 1`): exact algebraic critical slowing down **`Θ(1/√t)`**:
   `1 / √(m₀⁻² + (2/3) t) ≤ m(t) ≤ 1 / √(m₀⁻² + (2/7) t)` for all `t ≥ 0`!
3. Supercritical (`κ > 1`): unstable origin repulsion `m(t) ≥ m₀ exp(c t)` while `0 < m(s) ≤ m*/2`,
   AND strict linear stability `κ (1 - (m*)²) - 1 < 0` at the broken-symmetry attractor `±m*`! -/
theorem glauber_critical_slowing_down_trichotomy :
    (∀ {κ : ℝ}, 0 ≤ κ → κ < 1 → ∀ (m : ℝ → ℝ),
      (∀ t : ℝ, 0 ≤ t → HasDerivAt m (-m t + cwTanh (κ * m t)) t) →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ m t) →
      ∀ t : ℝ, 0 ≤ t → m t ≤ m 0 * Real.exp (-(1 - κ) * t)) ∧
    (∀ (m : ℝ → ℝ),
      (∀ t : ℝ, 0 ≤ t → HasDerivAt m (-m t + cwTanh (m t)) t) →
      (∀ t : ℝ, 0 ≤ t → 0 < m t ∧ m t ≤ 1) →
      ∀ t : ℝ, 0 ≤ t →
        1 / Real.sqrt ((m 0)⁻¹ ^ 2 + (2 / 3) * t) ≤ m t ∧
        m t ≤ 1 / Real.sqrt ((m 0)⁻¹ ^ 2 + (2 / 7) * t)) ∧
    (∀ {κ m_star : ℝ}, 1 < κ → m_star ∈ Set.Ioo (0 : ℝ) 1 → m_star = cwTanh (κ * m_star) →
      (κ * (1 - m_star ^ 2) - 1 < 0) ∧
      (∀ (m : ℝ → ℝ) (t : ℝ), 0 ≤ t →
        (∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt m (-m s + cwTanh (κ * m s)) s) →
        (∀ s ∈ Set.Icc (0 : ℝ) t, 0 < m s ∧ m s ≤ m_star / 2) →
        let c : ℝ := cwTanh (κ * (m_star / 2)) / (m_star / 2) - 1
        0 < c ∧ m 0 * Real.exp (c * t) ≤ m t)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro κ hκ0 hκ1 m hode hnn t ht
    set g : ℝ → ℝ := fun s => Real.exp ((1 - κ) * s) * m s
    have hg_d : ∀ s : ℝ, 0 ≤ s →
        HasDerivAt g (Real.exp ((1 - κ) * s) * (cwTanh (κ * m s) - κ * m s)) s := fun s hs => by
      have hlin : HasDerivAt (fun x : ℝ => (1 - κ) * x) (1 - κ) s := by
        simpa using (hasDerivAt_id s).const_mul (1 - κ)
      have he : HasDerivAt (fun x : ℝ => Real.exp ((1 - κ) * x))
          (Real.exp ((1 - κ) * s) * (1 - κ)) s := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_exp ((1 - κ) * s)).comp s hlin
      exact (he.mul (hode s hs)).congr_deriv (by ring)
    have hanti : AntitoneOn g (Set.Icc 0 t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun s hs => (hg_d s hs.1).continuousAt.continuousWithinAt)
        (fun s hs => (hg_d s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
        fun s hs => by
          have hs0 : 0 ≤ s := (interior_subset hs).1
          rw [(hg_d s hs0).deriv]
          have hle := cwTanh_le_self (mul_nonneg hκ0 (hnn s hs0))
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hgt := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    dsimp only [g] at hgt; simp only [mul_zero, Real.exp_zero, one_mul] at hgt
    have hmul := mul_le_mul_of_nonneg_right hgt (Real.exp_pos (-(1 - κ) * t)).le
    have hl : Real.exp ((1 - κ) * t) * m t * Real.exp (-(1 - κ) * t) = m t := by
      rw [mul_right_comm, ← Real.exp_add, show (1 - κ) * t + -(1 - κ) * t = 0 by ring,
        Real.exp_zero, one_mul]
    linarith
  · intro m hode hbd t ht
    set y : ℝ → ℝ := fun s => (m s ^ 2)⁻¹
    have hy_d : ∀ s : ℝ, 0 ≤ s →
        HasDerivAt y (2 * (m s - cwTanh (m s)) / m s ^ 3) s := fun s hs => by
      have hm_pos : 0 < m s := (hbd s hs).1
      have hsq : HasDerivAt (fun x => m x ^ 2) (2 * m s * (-m s + cwTanh (m s))) s := by
        simpa using (hode s hs).pow 2
      refine (hsq.inv (pow_ne_zero 2 (ne_of_gt hm_pos))).congr_deriv ?_
      have hne : m s ≠ 0 := ne_of_gt hm_pos
      field_simp [hne]; ring
    have hlo_m : ∀ s : ℝ, 0 ≤ s → (2 / 7 : ℝ) ≤ 2 * (m s - cwTanh (m s)) / m s ^ 3 := fun s hs => by
      have hm_pos := (hbd s hs).1
      have h7 := cwTanh_le_self_sub_cube_div_seven ⟨hm_pos.le, (hbd s hs).2⟩
      rw [le_div_iff₀ (pow_pos hm_pos 3)]; linarith
    have hhi_m : ∀ s : ℝ, 0 ≤ s → 2 * (m s - cwTanh (m s)) / m s ^ 3 ≤ (2 / 3 : ℝ) := fun s hs => by
      have hm_pos := (hbd s hs).1
      have h3 := self_sub_cube_div_three_le_cwTanh hm_pos.le
      rw [div_le_iff₀ (pow_pos hm_pos 3)]; linarith
    have hd_lo : ∀ s : ℝ, 0 ≤ s →
        HasDerivAt (fun x => y x - (2 / 7) * x) (2 * (m s - cwTanh (m s)) / m s ^ 3 - 2 / 7) s := fun s hs =>
      (hy_d s hs).sub (by simpa using (hasDerivAt_id s).const_mul (2 / 7 : ℝ))
    have hd_hi : ∀ s : ℝ, 0 ≤ s →
        HasDerivAt (fun x => y x - (2 / 3) * x) (2 * (m s - cwTanh (m s)) / m s ^ 3 - 2 / 3) s := fun s hs =>
      (hy_d s hs).sub (by simpa using (hasDerivAt_id s).const_mul (2 / 3 : ℝ))
    have hmono_lo : MonotoneOn (fun s => y s - (2 / 7) * s) (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s hs => (hd_lo s hs.1).continuousAt.continuousWithinAt)
        (fun s hs => (hd_lo s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
        fun s hs => by
          have hs0 := (interior_subset hs).1
          rw [(hd_lo s hs0).deriv]; linarith [hlo_m s hs0]
    have hanti_hi : AntitoneOn (fun s => y s - (2 / 3) * s) (Set.Icc 0 t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun s hs => (hd_hi s hs.1).continuousAt.continuousWithinAt)
        (fun s hs => (hd_hi s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
        fun s hs => by
          have hs0 := (interior_subset hs).1
          rw [(hd_hi s hs0).deriv]; linarith [hhi_m s hs0]
    have hy_lo : (m 0)⁻¹ ^ 2 + (2 / 7) * t ≤ y t := by
      have h1 := hmono_lo ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      simp only [y, mul_zero, sub_zero, inv_pow] at h1 ⊢; linarith
    have hy_hi : y t ≤ (m 0)⁻¹ ^ 2 + (2 / 3) * t := by
      have h1 := hanti_hi ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      simp only [y, mul_zero, sub_zero, inv_pow] at h1 ⊢; linarith
    have hm_t_pos : 0 < m t := (hbd t ht).1
    have hpos_den_hi : 0 < (m 0)⁻¹ ^ 2 + (2 / 3) * t := by
      have := (hbd 0 le_rfl).1; positivity
    have hpos_den_lo : 0 < (m 0)⁻¹ ^ 2 + (2 / 7) * t := by
      have := (hbd 0 le_rfl).1; positivity
    constructor
    · rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos_den_hi)]
      have hsq : 1 ≤ m t ^ 2 * ((m 0)⁻¹ ^ 2 + (2 / 3) * t) := by
        have := mul_le_mul_of_nonneg_left hy_hi (sq_nonneg (m t))
        have hc : m t ^ 2 * y t = 1 := mul_inv_cancel₀ (pow_ne_zero 2 (ne_of_gt hm_t_pos))
        linarith
      have hr : (1 : ℝ) ^ 2 ≤ (m t * Real.sqrt ((m 0)⁻¹ ^ 2 + (2 / 3) * t)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hpos_den_hi.le]; linarith
      have ha_nn : 0 ≤ m t * Real.sqrt ((m 0)⁻¹ ^ 2 + (2 / 3) * t) := by positivity
      nlinarith
    · rw [le_div_iff₀ (Real.sqrt_pos.mpr hpos_den_lo)]
      have hsq : m t ^ 2 * ((m 0)⁻¹ ^ 2 + (2 / 7) * t) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hy_lo (sq_nonneg (m t))
        have hc : m t ^ 2 * y t = 1 := mul_inv_cancel₀ (pow_ne_zero 2 (ne_of_gt hm_t_pos))
        linarith
      have hr : (m t * Real.sqrt ((m 0)⁻¹ ^ 2 + (2 / 7) * t)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hpos_den_lo.le]; linarith
      nlinarith [Real.sqrt_nonneg ((m 0)⁻¹ ^ 2 + (2 / 7) * t)]
  · intro κ m_star hκ hm_mem hfix
    have hκ_pos : 0 < κ := by linarith
    have hsec_anti : ∀ a b : ℝ, 0 < a → a < b →
        cwTanh (κ * b) / b < cwTanh (κ * a) / a := fun a b ha hab => by
      set q : ℝ → ℝ := fun x => cwTanh (κ * x) - (cwTanh (κ * b) / b) * x
      have hq_d : ∀ x : ℝ, HasDerivAt q (κ * (1 - cwTanh (κ * x) ^ 2) - cwTanh (κ * b) / b) x := fun x => by
        have hlin : HasDerivAt (fun y : ℝ => κ * y) κ x := by
          simpa using (hasDerivAt_id x).const_mul κ
        have h1 : HasDerivAt (fun y : ℝ => cwTanh (κ * y)) (κ * (1 - cwTanh (κ * x) ^ 2)) x := by
          simpa only [Function.comp_def, mul_comm] using (hasDerivAt_cwTanh (κ * x)).comp x hlin
        have h2 : HasDerivAt (fun y : ℝ => (cwTanh (κ * b) / b) * y) (cwTanh (κ * b) / b) x := by
          simpa using (hasDerivAt_id x).const_mul (cwTanh (κ * b) / b)
        exact h1.sub h2
      have hq'_anti : StrictAntiOn (fun x => κ * (1 - cwTanh (κ * x) ^ 2) - cwTanh (κ * b) / b)
          (Set.Ici 0) := fun u hu v hv huv => by
        have h1 := cwTanh_strictMono (mul_lt_mul_of_pos_left huv hκ_pos)
        have h2 := cwTanh_nonneg (mul_nonneg hκ_pos.le hu)
        have hsq : cwTanh (κ * u) ^ 2 < cwTanh (κ * v) ^ 2 := by nlinarith
        nlinarith
      by_contra hge; push_neg at hge
      have hqa : q a ≤ 0 := by
        dsimp only [q]
        have : cwTanh (κ * a) ≤ (cwTanh (κ * b) / b) * a := by
          have := (div_le_div_iff₀ ha (by linarith : 0 < b)).mp hge
          rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < b)]; linarith
        linarith
      have hq0 : q 0 = 0 := by simp [q, cwTanh_zero]
      have hqb : q b = 0 := by dsimp only [q]; field_simp [show b ≠ 0 by linarith]; ring
      obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope q
        (fun x => κ * (1 - cwTanh (κ * x) ^ 2) - cwTanh (κ * b) / b) ha
        (fun x _ => (hq_d x).continuousAt.continuousWithinAt) (fun x _ => hq_d x)
      obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope q
        (fun x => κ * (1 - cwTanh (κ * x) ^ 2) - cwTanh (κ * b) / b) hab
        (fun x _ => (hq_d x).continuousAt.continuousWithinAt) (fun x _ => hq_d x)
      have hs1_np : κ * (1 - cwTanh (κ * c1) ^ 2) - cwTanh (κ * b) / b ≤ 0 := by
        rw [hs1, hq0, sub_zero, sub_zero]; exact div_nonpos_of_nonpos_of_nonneg hqa ha.le
      have hs2_nn : 0 ≤ κ * (1 - cwTanh (κ * c2) ^ 2) - cwTanh (κ * b) / b := by
        rw [hs2, hqb, zero_sub]; exact div_nonneg (by linarith) (by linarith)
      have hlt_c := hq'_anti hc1.1.le (hc1.1.trans (hc1.2.trans hc2.1)).le (hc1.2.trans hc2.1)
      linarith
    have hstab : κ * (1 - m_star ^ 2) - 1 < 0 := by
      have hd_t : ∀ x : ℝ, HasDerivAt (fun y : ℝ => cwTanh (κ * y))
          (κ * (1 - cwTanh (κ * x) ^ 2)) x := fun x => by
        have hlin : HasDerivAt (fun y : ℝ => κ * y) κ x := by
          simpa using (hasDerivAt_id x).const_mul κ
        simpa only [Function.comp_def, mul_comm] using (hasDerivAt_cwTanh (κ * x)).comp x hlin
      obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (fun x => cwTanh (κ * x))
        (fun x => κ * (1 - cwTanh (κ * x) ^ 2)) hm_mem.1
        (fun x _ => (hd_t x).continuousAt.continuousWithinAt) (fun x _ => hd_t x)
      rw [mul_zero, cwTanh_zero, sub_zero, sub_zero, ← hfix, div_self (ne_of_gt hm_mem.1)] at hcs
      have h1 := cwTanh_strictMono (mul_lt_mul_of_pos_left hc.2 hκ_pos)
      have h2 := cwTanh_nonneg (mul_nonneg hκ_pos.le hc.1.le)
      rw [← hfix] at h1
      have hsq : cwTanh (κ * c) ^ 2 < m_star ^ 2 := by nlinarith
      nlinarith
    refine ⟨hstab, fun m t ht hode hbd => ?_⟩
    set c : ℝ := cwTanh (κ * (m_star / 2)) / (m_star / 2) - 1
    have hc_pos : 0 < c := by
      have h1 := hsec_anti (m_star / 2) m_star (by linarith [hm_mem.1]) (by linarith [hm_mem.1])
      rw [← hfix, div_self (ne_of_gt hm_mem.1)] at h1
      dsimp only [c]; linarith
    refine ⟨hc_pos, ?_⟩
    set g : ℝ → ℝ := fun s => Real.exp (-(c * s)) * m s
    have hg_d : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt g (Real.exp (-(c * s)) * (cwTanh (κ * m s) - (1 + c) * m s)) s := fun s hs => by
      have hlin : HasDerivAt (fun x : ℝ => -(c * x)) (-c) s :=
        ((hasDerivAt_id s).const_mul c).neg.congr_deriv (by ring)
      have he : HasDerivAt (fun x : ℝ => Real.exp (-(c * x)))
          (Real.exp (-(c * s)) * (-c)) s := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-(c * s))).comp s hlin
      exact (he.mul (hode s hs)).congr_deriv (by ring)
    have hmono : MonotoneOn g (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s hs => (hg_d s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hg_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        fun s hs => by
          have hs_mem := interior_subset hs
          rw [(hg_d s hs_mem).deriv]
          have hm_s := hbd s hs_mem
          have hsec : 1 + c ≤ cwTanh (κ * m s) / m s := by
            rcases eq_or_lt_of_le hm_s.2 with heq | hlt
            · rw [heq]; dsimp only [c]; linarith
            · have := hsec_anti (m s) (m_star / 2) hm_s.1 hlt
              dsimp only [c]; linarith
          have hge : (1 + c) * m s ≤ cwTanh (κ * m s) := (le_div_iff₀ hm_s.1).mp hsec
          exact mul_nonneg (Real.exp_pos _).le (by linarith)
    have hgt := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    dsimp only [g] at hgt; simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at hgt
    have hmul := mul_le_mul_of_nonneg_left hgt (Real.exp_pos (c * t)).le
    have hr : Real.exp (c * t) * (Real.exp (-(c * t)) * m t) = m t := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith

/-! ### 5. Theorem 4: Concrete Quantitative Witnesses -/

/-- Concrete witnesses verifying every pillar of `D46`. -/
theorem curie_weiss_d46_witness :
    (HasDerivAt (fun m : ℝ => 2 * (1 : ℝ)⁻¹ * m / (1 - m ^ 2) ^ 2) 2 0 ∧
      (1 / 24 : ℝ) ≤ (1 : ℝ)⁻¹ * cwArtanh (1 / 2) - 1 * (1 / 2) ∧
      (1 : ℝ)⁻¹ * cwArtanh (1 / 2) - 1 * (1 / 2) ≤ 1 / 24 + 1 / 120) ∧
    (0 < (1 : ℝ) * Real.sqrt (1 - ((2 : ℝ) * 1)⁻¹) -
      (2 : ℝ)⁻¹ * cwArtanh (Real.sqrt (1 - ((2 : ℝ) * 1)⁻¹)) ∧
      ∃ m_star ∈ Set.Ioo (0 : ℝ) 1,
        m_star = cwTanh (2 * m_star) ∧
        curieWeissFreeEnergy 2 1 0 m_star < curieWeissFreeEnergy 2 1 0 0) ∧
    (Real.exp (-(1 / 2 : ℝ) * 20) < 1 / 1000 ∧
      (1 / 4 : ℝ) < 1 / Real.sqrt ((1 : ℝ)⁻¹ ^ 2 + (2 / 3) * 20)) ∧
    (curieWeissZ 2 1 1 0 = 2 + 2 * Real.exp 1 ∧
      (3 : ℝ)⁻¹ * Real.exp (-2 * curieWeissFreeEnergy 1 1 0 0) ≤ curieWeissZ 2 1 1 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h3 := (curie_weiss_phase_transition_and_landau_exponents (β := 1) (J := 1)
      (by norm_num) (by norm_num)).2.2.1 (by norm_num)
    have h4 := h3.1.2.2.2
    have hiso := h3.2 (1 / 2) ⟨by norm_num, by norm_num⟩
    have hi1 := hiso.1; have hi2 := hiso.2; norm_num at hi1 hi2
    exact ⟨by simpa using h4, by linarith, by linarith⟩
  · have h2 := (curie_weiss_phase_transition_and_landau_exponents (β := 2) (J := 1)
      (by norm_num) (by norm_num)).2.1 (by norm_num)
    have h5 := (curie_weiss_phase_transition_and_landau_exponents (β := 2) (J := 1)
      (by norm_num) (by norm_num)).2.2.2.2 (by norm_num)
    obtain ⟨m_star, hm, hfix, _, _, _, hlt, _, _⟩ := h2
    exact ⟨h5.2.1, m_star, hm, by simpa using hfix, hlt⟩
  · constructor
    · have hexp10 : (1000 : ℝ) < Real.exp 10 := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 6
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
        norm_num at hsum; linarith
      rw [show -(1 / 2 : ℝ) * 20 = -10 by norm_num, Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos 10) (by norm_num)).mpr (by norm_num; exact hexp10)
    · rw [show ((1 : ℝ)⁻¹ ^ 2 + (2 / 3) * 20 : ℝ) = 43 / 3 by norm_num]
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (Real.sqrt (43 / 3 : ℝ)) ^ 2 < (4 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (43 / 3 : ℝ)]
  · have hZ2 : curieWeissZ 2 1 1 0 = 2 + 2 * Real.exp 1 := by
      unfold curieWeissZ
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
      norm_num; ring
    have hlo := (curie_weiss_free_energy_and_self_consistency (β := 1) (J := 1) (h := 0)
      (by norm_num)).2.2 (N := 2) (by decide) 1 (by simp)
    norm_num at hlo
    exact ⟨hZ2, by simpa using hlo⟩

end TheoryLab.NNSubRiemannian

