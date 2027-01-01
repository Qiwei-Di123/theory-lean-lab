import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A49SwiGLUSignDichotomyAndPhase0
import TheoryLab.NNSubRiemannian.O55BilinearCriticalAndUnbalanced

/-!
# A53 (`A-4` | `A48 × A49 × O52 × O55`):
# Discrete-GD `SwiGLU` Exact `balG` Isomorphism, Exact `1 / η` Edge-of-Stability Threshold &
# Loss Floors, Closed-Form Readout Period-2 EoS Cycle, and Phase-0 Sign-Dichotomy Step

Bridges `FRAMEWORK.md` **`A-4`** (*"open: discrete fixed-step GD"*) directly to **`O-2`**
(`O55.balG`, `O55.balG_global_conv_half_to_one`) on `A48`/`A49`'s exact unpaired balanced
`SwiGLU` conditional-selection objective `condSelLoss c s = (1/4)((c² silu(s) - 1)² + (c² silu(-s))²)`:

1. **Exact Readout Factorization, Loss Split & Exact `O55.balG` Isomorphism (`∀ c, s, η ∈ ℝ`)**:
   - `condSelAlpha s := silu s * (1 + exp (-2 * s))` (`= 1 / condSelOptU s` for `s > 0`).
   - `condSelGradC_exact_factor`: **`condSelGradC c s = c * silu s * (c² * condSelAlpha s - 1)`**
     (zero remainder, for ALL `c, s ∈ ℝ`!).
   - `condSelLoss_eq_opt_add_sq`:
     **`condSelLoss c s = (1 / 4) / (1 + exp (2 * s)) + (1 / 4) / (1 + exp (-2 * s)) * (c² * condSelAlpha s - 1)²`**.
   - `condSelHessCC_at_opt_eq`: for ALL `s > 0`, **`condSelHessCC (√(condSelOptU s)) s = 2 * silu s`**
     (sharpening `A48.condSel_eos_curvature_growth`'s lower bound `≥ s`).
   - `condSel_fixed_s_eq_balG`: setting **`ζ := η * silu s`** and
     **`u_t := η * silu s * condSelAlpha s * c_t²`**, the exact discrete readout GD step
     `c_{t+1} = c_t - η * condSelGradC c_t s` satisfies **`u_{t+1} = balG ζ u_t`** identically!

2. **Exact `1 / η` EoS Threshold, Universal Crossing & Quantitative Loss Floors (`∀ η > 0`)**:
   - `condSel_eos_exact_threshold_iff`: for ALL `η > 0, s > 0`,
     `|1 - η * condSelHessCC (√(condSelOptU s)) s| < 1 ↔ silu s < 1 / η`,
     `= -1 ↔ silu s = 1 / η`, and `< -1 ↔ 1 / η < silu s`.
   - `condSel_eos_exceeded_of_large_s`: for ALL `η > 0, s ≥ max 2 (2 / η)`,
     `1 - η * condSelHessCC (√(condSelOptU s)) s < -1`.
   - `condSel_eos_loss_floor`: for ALL `η > 0, c ∈ ℝ`:
     * `0 ≤ s ∧ silu s ≤ 1 / η ⇒ s ≤ 2 / η ∧ condSelLoss c s ≥ (1/4) / (1 + exp (4 / η)) > 0`;
     * `2 ≤ s ∧ silu s ≤ 1 / η ⇒ s ≤ 5 / (4 η) ∧ condSelLoss c s ≥ (1/4) / (1 + exp (5 / (2 η))) > 0`.

3. **Fixed-`s` `O55` Self-Stabilization, EoS Non-Convergence & Closed-Form Period-2 Cycle**:
   - `condSel_fixed_s_subcrit_global_conv`: transferring `O55.balG_global_conv_half_to_one`,
     whenever `1/2 < η * silu s ≤ 1` and `0 < η * silu s * condSelAlpha s * c₀² < 1 + η * silu s`,
     readout GD converges globally to `c_t² → condSelOptU s` and `condSelLoss c_t s → (1/4)/(1 + exp(2s))`.
   - `condSel_fixed_s_no_opt_conv`: whenever `η > 0, s > 0, 1 / η < silu s`, any readout GD
     trajectory with `∀ T, ∃ t ≥ T, c_t² * condSelAlpha s ≠ 1` cannot converge to the optimal loss
     `(1/4) / (1 + exp (2 * s))` (multiplier `1 - 2 η silu s < -1`).
   - `condSel_fixed_s_exact_period2_eos`: whenever `1 < η * silu s`, constructs an exact
     closed-form **period-2 EoS limit cycle** `(c₁, c₂)` (`0 < c₂ < c₁`) of `SwiGLU` readout GD with
     strictly positive excess loss above `(1/4) / (1 + exp (2 * s))` at both states!

4. **Exact 2D Discrete-GD Phase-0 Sign Dichotomy from `s₀ = 0` (`∀ η > 0, c₀ > 0`)**:
   - `swiglu_discrete_phase0_escape_one_step`: exact 1-step 2D GD from `(c₀, 0)` (`L₀ = 1/4`) yields
     `c₁ = c₀, s₁ = η c₀² / 4 > 0`, and `condSelLoss c₁ s₁ < 1/4` whenever `c₀² * condSelAlpha s₁ < 2`.
   - `swiglu_discrete_wrong_sign_one_step`: on `a = -t = c`, 1 step from `(c₀, 0)` yields
     `c₁ = c₀, s₁ = -η c₀² / 4 < 0` and `negCondSelLoss c₁ s₁ > 1/8` strictly!

5. **Concrete Witness (`a53_swiglu_discrete_eos_witness`)**:
   - `s = 2`: `η = 1/2` gives `1/2 < η silu 2 < 1` (global `O55` convergence), while
     `η = 3/5` gives `1 < η silu 2 < 6/5 < √5 - 1` (exact closed-form period-2 EoS limit cycle!);
   - `s = 3, η = 1/2`: `silu 3 > 2 = 1/η` (strictly past EoS, non-convergence);
   - `c₀ = 1, η = 1/2, s₀ = 0`: right-sign `s₁ = 1/8 > 0, L₁ < 1/4` vs wrong-sign `s₁ = -1/8 < 0, L₁ > 1/8`.
-/

open Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.A48SwiGLU
open TheoryLab.NNSubRiemannian.A49SwiGLUPhase0
open TheoryLab.NNSubRiemannian.O55BilinearFull

namespace TheoryLab.NNSubRiemannian.A53SwiGLUDiscrete

/-! ### 1. Exact Readout Factorization, Loss Split & `O55.balG` Isomorphism -/

/-- Effective curvature scale `α(s) = silu(s) * (1 + exp(-2 s))` (`= 1 / condSelOptU s` for `s > 0`). -/
noncomputable def condSelAlpha (s : ℝ) : ℝ :=
  silu s * (1 + Real.exp (-2 * s))

/-- One step of exact 2D discrete GD on `condSelLoss`. -/
noncomputable def condSelGDStep (η : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - η * condSelGradC p.1 p.2, p.2 - η * condSelGradS p.1 p.2)

/-- One step of exact 1D discrete readout GD at fixed gate logit `s`. -/
noncomputable def condSelReadoutStep (η s c : ℝ) : ℝ :=
  c - η * condSelGradC c s

/-- One step of exact 2D discrete GD on the wrong-sign manifold `negCondSelLoss`. -/
noncomputable def negCondSelGDStep (η : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - η * negCondSelGradC p.1 p.2, p.2 - η * negCondSelGradS p.1 p.2)

private lemma silu_pos_aux {s : ℝ} (hs : 0 < s) : 0 < silu s := by
  unfold silu sigmoid
  exact mul_pos hs (div_pos one_pos (by linarith [Real.exp_pos (-s)]))

lemma condSelAlpha_pos {s : ℝ} (hs : 0 < s) : 0 < condSelAlpha s := by
  unfold condSelAlpha
  exact mul_pos (silu_pos_aux hs) (by linarith [Real.exp_pos (-2 * s)])

lemma condSelAlpha_eq_inv_optU {s : ℝ} (hs : 0 < s) :
    condSelAlpha s = (condSelOptU s)⁻¹ := by
  unfold condSelAlpha condSelOptU; rw [one_div, inv_inv]

/-- Exact zero-remainder readout gradient factorization:
`condSelGradC c s = c * silu s * (c² * condSelAlpha s - 1)` for ALL `c, s ∈ ℝ`. -/
theorem condSelGradC_exact_factor (c s : ℝ) :
    condSelGradC c s = c * silu s * (c ^ 2 * condSelAlpha s - 1) := by
  unfold condSelGradC condSelAlpha
  rw [silu_neg_eq_neg_exp_mul_silu]
  have hE : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by rw [sq, ← Real.exp_add]; congr 1; ring
  rw [show c ^ 2 * (-Real.exp (-s) * silu s) * (-Real.exp (-s) * silu s) =
      c ^ 2 * (Real.exp (-s) ^ 2) * silu s ^ 2 by ring, hE]
  ring

/-- Exact loss split into optimal floor `(1/4) / (1 + e^{2s})` plus quadratic excess in
`c² * condSelAlpha s - 1` for ALL `c, s ∈ ℝ`. -/
theorem condSelLoss_eq_opt_add_sq (c s : ℝ) :
    condSelLoss c s =
      (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) +
      (1 / 4 : ℝ) / (1 + Real.exp (-2 * s)) * (c ^ 2 * condSelAlpha s - 1) ^ 2 := by
  unfold condSelLoss condSelAlpha
  rw [silu_neg_eq_neg_exp_mul_silu]
  have hE1 : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hE2 : Real.exp (-2 * s) = (Real.exp (2 * s))⁻¹ := by
    rw [show (-2 * s : ℝ) = -(2 * s) by ring, Real.exp_neg]
  have hE_pos : 0 < Real.exp (2 * s) := Real.exp_pos (2 * s)
  have hd1 : 0 < 1 + Real.exp (2 * s) := by linarith
  rw [show (c ^ 2 * (-Real.exp (-s) * silu s)) ^ 2 =
      Real.exp (-s) ^ 2 * (c ^ 2 * silu s) ^ 2 by ring, hE1, hE2]
  field_simp [hE_pos.ne', hd1.ne']; ring

/-- Exact Hessian `∂²L/∂c²` at optimal readout `c* = √(condSelOptU s)` equals `2 * silu s`
for ALL `s > 0` (sharpening `A48.condSel_eos_curvature_growth`'s `≥ s`). -/
theorem condSelHessCC_at_opt_eq {s : ℝ} (hs : 0 < s) :
    condSelHessCC (Real.sqrt (condSelOptU s)) s = 2 * silu s := by
  have hsilu : 0 < silu s := silu_pos_aux hs
  have hden : 0 < 1 + Real.exp (-2 * s) := by linarith [Real.exp_pos (-2 * s)]
  have hu_nn : 0 ≤ condSelOptU s := by unfold condSelOptU; positivity
  have hE : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by rw [sq, ← Real.exp_add]; congr 1; ring
  unfold condSelHessCC
  rw [Real.sq_sqrt hu_nn, silu_neg_eq_neg_exp_mul_silu]
  have hsq : (-Real.exp (-s) * silu s) ^ 2 = Real.exp (-2 * s) * silu s ^ 2 := by
    rw [← hE]; ring
  have hmul : (-Real.exp (-s) * silu s) * (-Real.exp (-s) * silu s) =
      Real.exp (-2 * s) * silu s ^ 2 := by rw [← sq, hsq]
  rw [show condSelOptU s * (-Real.exp (-s) * silu s) * (-Real.exp (-s) * silu s) =
      condSelOptU s * ((-Real.exp (-s) * silu s) * (-Real.exp (-s) * silu s)) by ring, hmul, hsq]
  unfold condSelOptU
  field_simp [hsilu.ne', hden.ne']; ring

/-- **Exact `A-4 × O-2` Isomorphism**:
Setting `ζ := η * silu s` and `u := η * silu s * condSelAlpha s * c²`, fixed-`s` discrete
readout GD on `SwiGLU` projects EXACTLY onto `O55.balG ζ`! -/
theorem condSel_fixed_s_eq_balG (η s c : ℝ) :
    let ζ := η * silu s
    let α := condSelAlpha s
    ζ * α * (condSelReadoutStep η s c) ^ 2 = balG ζ (ζ * α * c ^ 2) := by
  intro ζ α
  unfold condSelReadoutStep balG
  rw [condSelGradC_exact_factor]
  dsimp only [ζ, α]; ring

/-- Iterated `O55.balG` correspondence for fixed-`s` readout GD (`∀ t : ℕ`). -/
lemma condSel_fixed_s_iter_balG (η s c₀ : ℝ) (t : ℕ) :
    let ζ := η * silu s
    let α := condSelAlpha s
    ζ * α * ((condSelReadoutStep η s)^[t] c₀) ^ 2 = (balG ζ)^[t] (ζ * α * c₀ ^ 2) := by
  intro ζ α
  induction t with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact condSel_fixed_s_eq_balG η s ((condSelReadoutStep η s)^[m] c₀)

/-! ### 2. Exact `1 / η` EoS Threshold, Universal Crossing & Quantitative Loss Floors -/

/-- Exact linearized Edge-of-Stability threshold at optimal readout: `silu s = 1 / η`! -/
theorem condSel_eos_exact_threshold_iff {η s : ℝ} (hη : 0 < η) (hs : 0 < s) :
    let mult := 1 - η * condSelHessCC (Real.sqrt (condSelOptU s)) s
    (|mult| < 1 ↔ silu s < 1 / η) ∧
    (mult = -1 ↔ silu s = 1 / η) ∧
    (mult < -1 ↔ 1 / η < silu s) := by
  intro mult
  have hM : mult = 1 - 2 * η * silu s := by
    dsimp only [mult]; rw [condSelHessCC_at_opt_eq hs]; ring
  have hsilu : 0 < silu s := silu_pos_aux hs
  rw [hM, abs_lt]
  refine ⟨⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩, ⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => ?_⟩⟩
  · have : η * silu s < 1 := by linarith [h.1]
    exact (lt_div_iff₀' hη).mpr this
  · have : η * silu s < 1 := (lt_div_iff₀' hη).mp h; linarith
  · have : 0 < η * silu s := mul_pos hη hsilu; linarith
  · have : η * silu s = 1 := by linarith
    field_simp [hη.ne']; linarith
  · have : η * silu s = 1 := by
      have := congr_arg (η * ·) h; field_simp [hη.ne'] at this; linarith
    linarith
  · have : 1 < η * silu s := by linarith
    exact (div_lt_iff₀' hη).mpr this
  · have : 1 < η * silu s := (div_lt_iff₀' hη).mp h; linarith

/-- Every fixed step `η > 0` strictly crosses EoS for all `s ≥ max 2 (2 / η)`. -/
theorem condSel_eos_exceeded_of_large_s {η s : ℝ} (hη : 0 < η) (hs : max 2 (2 / η) ≤ s) :
    1 - η * condSelHessCC (Real.sqrt (condSelOptU s)) s < -1 := by
  have hs2 : 2 ≤ s := (le_max_left _ _).trans hs
  have hs_eta : 2 / η ≤ s := (le_max_right _ _).trans hs
  have hs_pos : 0 < s := by linarith
  refine (condSel_eos_exact_threshold_iff hη hs_pos).2.2.mpr ?_
  have he_lt : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 + Real.exp (-s) := by linarith [Real.exp_pos (-s)]
  have hsilu_gt : s / 2 < silu s := by
    unfold silu sigmoid
    rw [show s * (1 / (1 + Real.exp (-s))) = s / (1 + Real.exp (-s)) by ring]
    exact div_lt_div_of_pos_left hs_pos hden (by linarith)
  have : 1 / η ≤ s / 2 := by
    have : 2 ≤ η * s := (div_le_iff₀' hη).mp hs_eta
    exact (div_le_iff₀' hη).mpr (by linarith)
  linarith

/-- Quantitative EoS loss floors: staying at or below `silu s ≤ 1 / η` forces a strictly
positive loss floor `(1/4) / (1 + exp(4 / η))` (and sharper `(1/4) / (1 + exp(5 / (2 η)))`
whenever `s ≥ 2`). -/
theorem condSel_eos_loss_floor {η c s : ℝ} (hη : 0 < η) (hs0 : 0 ≤ s) (hle : silu s ≤ 1 / η) :
    (s ≤ 2 / η ∧ (1 / 4 : ℝ) / (1 + Real.exp (4 / η)) ≤ condSelLoss c s) ∧
    (2 ≤ s → s ≤ 5 / (4 * η) ∧ (1 / 4 : ℝ) / (1 + Real.exp (5 / (2 * η))) ≤ condSelLoss c s) := by
  have hden : 0 < 1 + Real.exp (-s) := by linarith [Real.exp_pos (-s)]
  have hbase : (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) ≤ condSelLoss c s := by
    rw [condSelLoss_eq_opt_add_sq]
    have hnn : 0 ≤ (1 / 4 : ℝ) / (1 + Real.exp (-2 * s)) * (c ^ 2 * condSelAlpha s - 1) ^ 2 := by
      positivity
    linarith
  have hs_le1 : s ≤ 2 / η := by
    have he1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hhalf : s / 2 ≤ silu s := by
      unfold silu sigmoid
      rw [show s * (1 / (1 + Real.exp (-s))) = s / (1 + Real.exp (-s)) by ring]
      exact div_le_div_of_nonneg_left hs0 hden (by linarith)
    have : η * s ≤ 2 := by
      have h1 : s / 2 ≤ 1 / η := hhalf.trans hle
      have h2 := mul_le_mul_of_nonneg_left h1 hη.le
      field_simp [hη.ne'] at h2; linarith
    exact (le_div_iff₀' hη).mpr this
  refine ⟨⟨hs_le1, ?_⟩, fun hs2 => ?_⟩
  · have hmono : 1 + Real.exp (2 * s) ≤ 1 + Real.exp (4 / η) := by
      have : 2 * s ≤ 4 / η := by ring_nf at hs_le1 ⊢; linarith
      linarith [Real.exp_le_exp.mpr this]
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hmono).trans hbase
  · have he2 : Real.exp (-s) ≤ 1 / 4 := by
      have hgt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hsq : (4 : ℝ) < Real.exp 2 := by
        have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; nlinarith
      have hle_s : Real.exp 2 ≤ Real.exp s := Real.exp_le_exp.mpr hs2
      have : (4 : ℝ) ≤ Real.exp s := le_trans hsq.le hle_s
      rw [Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos s) (by norm_num)).mpr (by linarith)
    have h45 : (4 / 5 : ℝ) * s ≤ silu s := by
      unfold silu sigmoid
      rw [show s * (1 / (1 + Real.exp (-s))) = s / (1 + Real.exp (-s)) by ring]
      calc (4 / 5 : ℝ) * s = s / (5 / 4) := by ring
        _ ≤ s / (1 + Real.exp (-s)) := div_le_div_of_nonneg_left hs0 hden (by linarith)
    have hs_le2 : s ≤ 5 / (4 * η) := by
      have h1 : (4 / 5 : ℝ) * s ≤ 1 / η := h45.trans hle
      have h2 := mul_le_mul_of_nonneg_left h1 hη.le
      field_simp [hη.ne'] at h2
      exact (le_div_iff₀' (by positivity : 0 < 4 * η)).mpr (by linarith)
    have hmono : 1 + Real.exp (2 * s) ≤ 1 + Real.exp (5 / (2 * η)) := by
      have : 2 * s ≤ 5 / (2 * η) := by
        have h := mul_le_mul_of_nonneg_left hs_le2 (by norm_num : (0 : ℝ) ≤ 2)
        have : 2 * (5 / (4 * η)) = 5 / (2 * η) := by ring
        linarith
      linarith [Real.exp_le_exp.mpr this]
    exact ⟨hs_le2, (div_le_div_of_nonneg_left (by norm_num) (by positivity) hmono).trans hbase⟩

/-! ### 3. Fixed-`s` `O55` Self-Stabilization, EoS Non-Convergence & Period-2 Limit Cycle -/

/-- **Subcritical Self-Stabilizing Convergence (`1/2 < η * silu s ≤ 1`)**:
Transfers `O55.balG_global_conv_half_to_one` directly to `SwiGLU` fixed-`s` readout GD! -/
theorem condSel_fixed_s_subcrit_global_conv {η s c₀ : ℝ}
    (hη : 0 < η) (hs : 0 < s) (hlo : 1 / 2 < η * silu s) (hhi : η * silu s ≤ 1)
    (hc0_pos : 0 < c₀) (hc0_hi : η * silu s * condSelAlpha s * c₀ ^ 2 < 1 + η * silu s) :
    let ct := fun t => (condSelReadoutStep η s)^[t] c₀
    Tendsto (fun t => ct t ^ 2) atTop (nhds (condSelOptU s)) ∧
    Tendsto (fun t => condSelLoss (ct t) s) atTop (nhds ((1 / 4 : ℝ) / (1 + Real.exp (2 * s)))) := by
  intro ct
  set ζ := η * silu s
  set α := condSelAlpha s
  have hζ_pos : 0 < ζ := mul_pos hη (silu_pos_aux hs)
  have hα_pos : 0 < α := condSelAlpha_pos hs
  have hu0_pos : 0 < ζ * α * c₀ ^ 2 := by positivity
  have hbal := balG_global_conv_half_to_one hlo hhi hu0_pos hc0_hi
  have h_u_eq : ∀ t, ζ * α * ct t ^ 2 = (balG ζ)^[t] (ζ * α * c₀ ^ 2) :=
    condSel_fixed_s_iter_balG η s c₀
  have h_c2 : Tendsto (fun t => ct t ^ 2) atTop (nhds (condSelOptU s)) := by
    have hEq : ∀ t, ct t ^ 2 = (balG ζ)^[t] (ζ * α * c₀ ^ 2) / (ζ * α) := fun t => by
      rw [← h_u_eq t]; field_simp [hζ_pos.ne', hα_pos.ne']
    have hlim := (hbal.div_const (ζ * α)).congr fun t => (hEq t).symm
    have hval : ζ / (ζ * α) = condSelOptU s := by
      rw [show α = (condSelOptU s)⁻¹ from condSelAlpha_eq_inv_optU hs]
      field_simp [hζ_pos.ne']
    rwa [hval] at hlim
  have h_loss : Tendsto (fun t => condSelLoss (ct t) s) atTop
      (nhds ((1 / 4 : ℝ) / (1 + Real.exp (2 * s)))) := by
    have he : Tendsto (fun t => ct t ^ 2 * α - 1) atTop (nhds 0) := by
      have h := (h_c2.mul_const α).sub tendsto_const_nhds
      have h0 : condSelOptU s * α - 1 = 0 := by
        rw [show α = (condSelOptU s)⁻¹ from condSelAlpha_eq_inv_optU hs]
        have hsp := silu_pos_aux hs
        have hu_pos : 0 < condSelOptU s := by unfold condSelOptU; positivity
        field_simp [hu_pos.ne']; ring
      simpa [h0] using h
    have h := tendsto_const_nhds (x := (1 / 4 : ℝ) / (1 + Real.exp (2 * s))) |>.add
      ((he.pow 2).const_mul ((1 / 4 : ℝ) / (1 + Real.exp (-2 * s))))
    simpa using h.congr fun t => (condSelLoss_eq_opt_add_sq (ct t) s).symm
  exact ⟨h_c2, h_loss⟩

/-- **Super-EoS Non-Convergence (`1 / η < silu s`)**:
Past the exact threshold `silu s = 1 / η`, no non-trivial readout GD trajectory can converge
to the optimal loss `(1/4) / (1 + exp (2 s))`. -/
theorem condSel_fixed_s_no_opt_conv {η s c₀ : ℝ}
    (hη : 0 < η) (hs : 0 < s) (hsuper : 1 / η < silu s)
    (hne : ∀ T : ℕ, ∃ t ≥ T, ((condSelReadoutStep η s)^[t] c₀) ^ 2 * condSelAlpha s ≠ 1) :
    ¬ Tendsto (fun t => condSelLoss ((condSelReadoutStep η s)^[t] c₀) s) atTop
        (nhds ((1 / 4 : ℝ) / (1 + Real.exp (2 * s)))) := by
  intro hL
  set ζ := η * silu s
  set α := condSelAlpha s
  have hζ_gt1 : 1 < ζ := (div_lt_iff₀' hη).mp hsuper
  set ct := fun t => (condSelReadoutStep η s)^[t] c₀
  set et := fun t => ct t ^ 2 * α - 1
  have hden2 : 0 < (1 / 4 : ℝ) / (1 + Real.exp (-2 * s)) := by positivity
  have he_sq : Tendsto (fun t => (et t) ^ 2) atTop (nhds 0) := by
    have hEq : ∀ t, (et t) ^ 2 = (condSelLoss (ct t) s - (1 / 4 : ℝ) / (1 + Real.exp (2 * s))) /
        ((1 / 4 : ℝ) / (1 + Real.exp (-2 * s))) := fun t => by
      rw [condSelLoss_eq_opt_add_sq]; field_simp [hden2.ne']; ring
    simpa using ((hL.sub tendsto_const_nhds).div_const _).congr fun t => (hEq t).symm
  have he_zero : Tendsto et atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      have h := he_sq.sqrt
      simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using h
  have hstep_e : ∀ t, et (t + 1) = et t * (1 - 2 * ζ + ζ * (ζ - 2) * et t + ζ ^ 2 * (et t) ^ 2) := by
    intro t
    have hct : ct (t + 1) = ct t * (1 - ζ * et t) := by
      change condSelReadoutStep η s (ct t) = _
      unfold condSelReadoutStep; rw [condSelGradC_exact_factor]
      dsimp only [ζ, α, et]; ring
    dsimp only [et]
    rw [hct]
    have : (ct t * (1 - ζ * et t)) ^ 2 * α - 1 =
        (1 - ζ * et t) ^ 2 * (1 + et t) - 1 := by dsimp only [et]; ring
    rw [this]; ring
  have hmult_lim : Tendsto (fun t => 1 - 2 * ζ + ζ * (ζ - 2) * et t + ζ ^ 2 * (et t) ^ 2)
      atTop (nhds (1 - 2 * ζ)) := by
    have h1 := (tendsto_const_nhds (x := 1 - 2 * ζ)).add (he_zero.const_mul (ζ * (ζ - 2)))
    have h2 := he_sq.const_mul (ζ ^ 2)
    simpa using h1.add h2
  rcases Filter.eventually_atTop.mp (hmult_lim.eventually (gt_mem_nhds (by linarith : 1 - 2 * ζ < -1)))
    with ⟨T, hT⟩
  rcases hne T with ⟨t₀, ht₀, hne₀⟩
  have he0_pos : 0 < |et t₀| := abs_pos.mpr (sub_ne_zero.mpr hne₀)
  have hgrow : ∀ k : ℕ, |et t₀| ≤ |et (t₀ + k)| := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
        have hlt := hT (t₀ + m) (by omega)
        have hgt1 : 1 < |1 - 2 * ζ + ζ * (ζ - 2) * et (t₀ + m) + ζ ^ 2 * (et (t₀ + m)) ^ 2| := by
          rw [abs_of_neg (by linarith)]; linarith
        calc |et t₀| ≤ |et (t₀ + m)| := ih
          _ = |et (t₀ + m)| * 1 := (mul_one _).symm
          _ ≤ |et (t₀ + m)| * |1 - 2 * ζ + ζ * (ζ - 2) * et (t₀ + m) + ζ ^ 2 * (et (t₀ + m)) ^ 2| :=
            mul_le_mul_of_nonneg_left hgt1.le (abs_nonneg _)
          _ = |et (t₀ + m) * (1 - 2 * ζ + ζ * (ζ - 2) * et (t₀ + m) + ζ ^ 2 * (et (t₀ + m)) ^ 2)| :=
            (abs_mul _ _).symm
          _ = |et (t₀ + (m + 1))| := by rw [← hstep_e (t₀ + m)]
  rcases Filter.eventually_atTop.mp (he_zero.abs.eventually (gt_mem_nhds (by simpa using he0_pos)))
    with ⟨T₁, hT₁⟩
  linarith [hgrow T₁, hT₁ (t₀ + T₁) (by omega)]

/-- **Exact Closed-Form Period-2 EoS Limit Cycle of `SwiGLU` Readout GD (`∀ η > 0, s > 0, 1 < η silu s`)**:
Explicitly constructs `0 < c₂ < c₁` swapping under `condSelReadoutStep η s`, both strictly above
the optimal loss `(1/4) / (1 + exp (2 * s))`! -/
theorem condSel_fixed_s_exact_period2_eos {η s : ℝ}
    (hη : 0 < η) (hs : 0 < s) (hsuper : 1 < η * silu s) :
    let ζ := η * silu s
    let α := condSelAlpha s
    let Δ := Real.sqrt ((ζ - 1) * (ζ + 3))
    let u₁ := (ζ + 1 + Δ) / 2
    let u₂ := (ζ + 1 - Δ) / 2
    let c₁ := Real.sqrt (u₁ / (ζ * α))
    let c₂ := Real.sqrt (u₂ / (ζ * α))
    0 < c₂ ∧ c₂ < c₁ ∧
    condSelReadoutStep η s c₁ = c₂ ∧
    condSelReadoutStep η s c₂ = c₁ ∧
    (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) < condSelLoss c₁ s ∧
    (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) < condSelLoss c₂ s := by
  intro ζ α Δ u₁ u₂ c₁ c₂
  have hζ_pos : 0 < ζ := by linarith
  have hα_pos : 0 < α := condSelAlpha_pos hs
  have hdisc : 0 < (ζ - 1) * (ζ + 3) := mul_pos (by linarith) (by linarith)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hdisc
  have hΔ_sq : Δ ^ 2 = (ζ - 1) * (ζ + 3) := Real.sq_sqrt hdisc.le
  have hsum : u₁ + u₂ = ζ + 1 := by dsimp only [u₁, u₂]; ring
  have hprod : u₁ * u₂ = 1 := by
    have : 4 * (u₁ * u₂) = (ζ + 1) ^ 2 - Δ ^ 2 := by dsimp only [u₁, u₂]; ring
    rw [hΔ_sq] at this; linarith
  have hu₁_gt_ζ : ζ < u₁ := by
    have h1 : (ζ - 1) ^ 2 < Δ ^ 2 := by rw [hΔ_sq]; nlinarith
    have h2 : ζ - 1 < Δ := by nlinarith
    dsimp only [u₁]; linarith
  have hu₁_gt_1 : 1 < u₁ := by linarith
  have hu₂_pos : 0 < u₂ := by nlinarith
  have hu₂_lt_1 : u₂ < 1 := by nlinarith
  have hc₂_pos : 0 < c₂ := Real.sqrt_pos.mpr (by positivity)
  have hc₂_lt_c₁ : c₂ < c₁ := Real.sqrt_lt_sqrt (by positivity)
    (div_lt_div_of_pos_right (by linarith) (by positivity))
  have hc₁_pos : 0 < c₁ := lt_trans hc₂_pos hc₂_lt_c₁
  have hc₁_sq : c₁ ^ 2 = u₁ / (ζ * α) := Real.sq_sqrt (by positivity)
  have hc₂_sq : c₂ ^ 2 = u₂ / (ζ * α) := Real.sq_sqrt (by positivity)
  have hstep1 : condSelReadoutStep η s c₁ = c₂ := by
    unfold condSelReadoutStep; rw [condSelGradC_exact_factor]
    have h1 : c₁ - η * (c₁ * silu s * (c₁ ^ 2 * α - 1)) = c₁ * (1 - (ζ * α * c₁ ^ 2 - ζ)) := by
      dsimp only [ζ]; ring
    rw [h1, hc₁_sq, show ζ * α * (u₁ / (ζ * α)) = u₁ by field_simp [hζ_pos.ne', hα_pos.ne']]
    have hpos_fac : 0 < 1 - (u₁ - ζ) := by linarith [hsum, hu₂_pos]
    have hsq_eq : (c₁ * (1 - (u₁ - ζ))) ^ 2 = c₂ ^ 2 := by
      rw [mul_pow, hc₁_sq, hc₂_sq, show 1 - (u₁ - ζ) = u₂ by linarith [hsum]]
      have : u₁ * u₂ ^ 2 = u₂ := by calc u₁ * u₂ ^ 2 = (u₁ * u₂) * u₂ := by ring
        _ = 1 * u₂ := by rw [hprod]
        _ = u₂ := one_mul _
      field_simp [hζ_pos.ne', hα_pos.ne']; linarith [this]
    have := congr_arg Real.sqrt hsq_eq
    rwa [Real.sqrt_sq (mul_nonneg hc₁_pos.le hpos_fac.le), Real.sqrt_sq hc₂_pos.le] at this
  have hstep2 : condSelReadoutStep η s c₂ = c₁ := by
    unfold condSelReadoutStep; rw [condSelGradC_exact_factor]
    have h1 : c₂ - η * (c₂ * silu s * (c₂ ^ 2 * α - 1)) = c₂ * (1 - (ζ * α * c₂ ^ 2 - ζ)) := by
      dsimp only [ζ]; ring
    rw [h1, hc₂_sq, show ζ * α * (u₂ / (ζ * α)) = u₂ by field_simp [hζ_pos.ne', hα_pos.ne']]
    have hpos_fac : 0 < 1 - (u₂ - ζ) := by linarith [hsum, hu₁_gt_1]
    have hsq_eq : (c₂ * (1 - (u₂ - ζ))) ^ 2 = c₁ ^ 2 := by
      rw [mul_pow, hc₂_sq, hc₁_sq, show 1 - (u₂ - ζ) = u₁ by linarith [hsum]]
      have : u₂ * u₁ ^ 2 = u₁ := by calc u₂ * u₁ ^ 2 = (u₁ * u₂) * u₁ := by ring
        _ = 1 * u₁ := by rw [hprod]
        _ = u₁ := one_mul _
      field_simp [hζ_pos.ne', hα_pos.ne']; linarith [this]
    have := congr_arg Real.sqrt hsq_eq
    rwa [Real.sqrt_sq (mul_nonneg hc₂_pos.le hpos_fac.le), Real.sqrt_sq hc₁_pos.le] at this
  have hexcess1 : (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) < condSelLoss c₁ s := by
    rw [condSelLoss_eq_opt_add_sq]
    have hne : c₁ ^ 2 * α - 1 ≠ 0 := by
      rw [hc₁_sq, show u₁ / (ζ * α) * α = u₁ / ζ by field_simp [hζ_pos.ne', hα_pos.ne']]
      have : 1 < u₁ / ζ := (one_lt_div hζ_pos).mpr hu₁_gt_ζ
      linarith
    have hpos : 0 < (1 / 4 : ℝ) / (1 + Real.exp (-2 * s)) * (c₁ ^ 2 * α - 1) ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero hne)
    linarith
  have hexcess2 : (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) < condSelLoss c₂ s := by
    rw [condSelLoss_eq_opt_add_sq]
    have hne : c₂ ^ 2 * α - 1 ≠ 0 := by
      rw [hc₂_sq, show u₂ / (ζ * α) * α = u₂ / ζ by field_simp [hζ_pos.ne', hα_pos.ne']]
      have : u₂ / ζ < 1 := (div_lt_one hζ_pos).mpr (by linarith)
      linarith
    have hpos : 0 < (1 / 4 : ℝ) / (1 + Real.exp (-2 * s)) * (c₂ ^ 2 * α - 1) ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero hne)
    linarith
  exact ⟨hc₂_pos, hc₂_lt_c₁, hstep1, hstep2, hexcess1, hexcess2⟩

/-! ### 4. Exact 2D Discrete-GD Phase-0 Sign Dichotomy from `s₀ = 0` -/

private lemma silu_zero_eq : silu 0 = 0 := by unfold silu; simp
private lemma siluDeriv_zero_eq : siluDeriv 0 = 1 / 2 := by unfold siluDeriv sigmoid; simp; norm_num

/-- Right-sign 1-step 2D discrete GD from exact `s₀ = 0` (`L₀ = 1/4`) strictly enters `{s > 0}`
and strictly drops loss whenever `c₀² * condSelAlpha (η c₀² / 4) < 2`. -/
theorem swiglu_discrete_phase0_escape_one_step {η c₀ : ℝ} (hη : 0 < η) (hc0 : 0 < c₀) :
    let p₁ := condSelGDStep η (c₀, 0)
    condSelLoss c₀ 0 = 1 / 4 ∧
    p₁.1 = c₀ ∧ p₁.2 = η * c₀ ^ 2 / 4 ∧ 0 < p₁.2 ∧
    (c₀ ^ 2 * condSelAlpha p₁.2 < 2 → condSelLoss p₁.1 p₁.2 < 1 / 4) := by
  intro p₁
  have hL0 : condSelLoss c₀ 0 = 1 / 4 := by
    unfold condSelLoss; rw [neg_zero, silu_zero_eq]; norm_num
  have hc1 : p₁.1 = c₀ := by
    dsimp only [p₁, condSelGDStep]; unfold condSelGradC; rw [neg_zero, silu_zero_eq]; ring
  have hs1 : p₁.2 = η * c₀ ^ 2 / 4 := by
    dsimp only [p₁, condSelGDStep]; unfold condSelGradS
    rw [neg_zero, silu_zero_eq, siluDeriv_zero_eq]; ring
  have hs1_pos : 0 < p₁.2 := by rw [hs1]; positivity
  refine ⟨hL0, hc1, hs1, hs1_pos, fun hlt => ?_⟩
  rw [hc1, condSelLoss_eq_opt_add_sq]
  have hα_pos : 0 < condSelAlpha p₁.2 := condSelAlpha_pos hs1_pos
  have hu_pos : 0 < c₀ ^ 2 * condSelAlpha p₁.2 := mul_pos (sq_pos_of_pos hc0) hα_pos
  have hE2 : Real.exp (-2 * p₁.2) = (Real.exp (2 * p₁.2))⁻¹ := by
    rw [show (-2 * p₁.2 : ℝ) = -(2 * p₁.2) by ring, Real.exp_neg]
  have hE_pos : 0 < Real.exp (2 * p₁.2) := Real.exp_pos (2 * p₁.2)
  have hd1 : 0 < 1 + Real.exp (2 * p₁.2) := by linarith
  have hdiff : (1 / 4 : ℝ) - ((1 / 4 : ℝ) / (1 + Real.exp (2 * p₁.2)) +
      (1 / 4 : ℝ) / (1 + Real.exp (-2 * p₁.2)) * (c₀ ^ 2 * condSelAlpha p₁.2 - 1) ^ 2) =
      (1 / 4 : ℝ) / (1 + Real.exp (-2 * p₁.2)) *
        (c₀ ^ 2 * condSelAlpha p₁.2) * (2 - c₀ ^ 2 * condSelAlpha p₁.2) := by
    rw [hE2]; field_simp [hE_pos.ne', hd1.ne']; ring
  have hpos : 0 < (1 / 4 : ℝ) / (1 + Real.exp (-2 * p₁.2)) *
      (c₀ ^ 2 * condSelAlpha p₁.2) * (2 - c₀ ^ 2 * condSelAlpha p₁.2) :=
    mul_pos (mul_pos (by positivity) hu_pos) (by linarith)
  linarith

/-- Wrong-sign 1-step 2D discrete GD on `a = -t = c` from exact `s₀ = 0` strictly enters `{s < 0}`
where `negCondSelLoss > 1/8` strictly! -/
theorem swiglu_discrete_wrong_sign_one_step {η c₀ : ℝ} (hη : 0 < η) (hc0 : 0 < c₀) :
    let p₁ := negCondSelGDStep η (c₀, 0)
    negCondSelLoss c₀ 0 = 1 / 4 ∧
    p₁.1 = c₀ ∧ p₁.2 = -(η * c₀ ^ 2 / 4) ∧ p₁.2 < 0 ∧
    1 / 8 < negCondSelLoss p₁.1 p₁.2 := by
  intro p₁
  have hL0 : negCondSelLoss c₀ 0 = 1 / 4 := by
    unfold negCondSelLoss signedCondSelLoss; rw [neg_zero, silu_zero_eq]; norm_num
  have hc1 : p₁.1 = c₀ := by
    dsimp only [p₁, negCondSelGDStep]; unfold negCondSelGradC signedCondSelGradP
    rw [neg_zero, silu_zero_eq]; ring
  have hs1 : p₁.2 = -(η * c₀ ^ 2 / 4) := by
    dsimp only [p₁, negCondSelGDStep]; unfold negCondSelGradS signedCondSelGradS
    rw [neg_zero, silu_zero_eq, siluDeriv_zero_eq]; ring
  have hs1_neg : p₁.2 < 0 := by rw [hs1]; linarith [show 0 < η * c₀ ^ 2 / 4 by positivity]
  exact ⟨hL0, hc1, hs1, hs1_neg,
    signedCondSel_strict_gt_eighth_of_nonpos (-(p₁.1 ^ 2)) hs1_neg.le⟩

/-! ### 5. Concrete Witness (`a53_swiglu_discrete_eos_witness`) -/

/-- **Concrete `A53` Witnesses**:
1. At `s = 2`: `η = 1/2` satisfies `1/2 < η * silu 2 < 1` (global `O55` convergence!), whereas
   `η = 3/5` satisfies `1 < η * silu 2 < 6/5` (exact closed-form period-2 EoS limit cycle!).
2. At `s = 3, η = 1/2`: `silu 3 > 2 = 1 / η` (strictly past EoS, non-convergence).
3. At `c₀ = 1, η = 1/2, s₀ = 0`: right-sign `s₁ = 1/8 > 0, L₁ < 1/4` vs wrong-sign
   `s₁ = -1/8 < 0, L₁ > 1/8`. -/
theorem a53_swiglu_discrete_eos_witness :
    (1 / 2 < (1 / 2 : ℝ) * silu 2 ∧ (1 / 2 : ℝ) * silu 2 ≤ 1) ∧
    (1 < (3 / 5 : ℝ) * silu 2 ∧
      ∃ c₁ c₂ : ℝ, 0 < c₂ ∧ c₂ < c₁ ∧
        condSelReadoutStep (3 / 5) 2 c₁ = c₂ ∧
        condSelReadoutStep (3 / 5) 2 c₂ = c₁ ∧
        (1 / 4 : ℝ) / (1 + Real.exp 4) < condSelLoss c₁ 2 ∧
        (1 / 4 : ℝ) / (1 + Real.exp 4) < condSelLoss c₂ 2) ∧
    (1 - (1 / 2 : ℝ) * condSelHessCC (Real.sqrt (condSelOptU 3)) 3 < -1 ∧
      ∀ c : ℝ, (1 / 4 : ℝ) / (1 + Real.exp (5 / (2 * (1 / 2 : ℝ)))) ≤ condSelLoss c 2 ∨
        1 / (1 / 2 : ℝ) < silu 2) ∧
    ((condSelGDStep (1 / 2) (1, 0)).2 = 1 / 8 ∧
      condSelLoss (condSelGDStep (1 / 2) (1, 0)).1 (condSelGDStep (1 / 2) (1, 0)).2 < 1 / 4 ∧
      (negCondSelGDStep (1 / 2) (1, 0)).2 = -1 / 8 ∧
      1 / 8 < negCondSelLoss (negCondSelGDStep (1 / 2) (1, 0)).1
        (negCondSelGDStep (1 / 2) (1, 0)).2) := by
  have he_lo : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.8 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2_lo : (7 : ℝ) < Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith
  have he2_hi : Real.exp 2 < (8 : ℝ) := by
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith
  have hsilu2_lo : (7 / 4 : ℝ) < silu 2 := by
    unfold silu sigmoid
    have hinv : Real.exp (-2) < 1 / 7 := by
      rw [Real.exp_neg]; exact (inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)).mpr (by linarith)
    have hden : 0 < 1 + Real.exp (-2) := by linarith [Real.exp_pos (-2)]
    rw [show (2 : ℝ) * (1 / (1 + Real.exp (-2))) = 2 / (1 + Real.exp (-2)) by ring]
    calc (7 / 4 : ℝ) = 2 / (1 + 1 / 7) := by norm_num
      _ < 2 / (1 + Real.exp (-2)) := div_lt_div_of_pos_left (by norm_num) hden (by linarith)
  have hsilu2_hi : silu 2 < (16 / 9 : ℝ) := by
    unfold silu sigmoid
    have hinv : (1 / 8 : ℝ) < Real.exp (-2) := by
      rw [Real.exp_neg]; exact (lt_inv_comm₀ (by norm_num) (Real.exp_pos 2)).mpr (by linarith)
    have hden : 0 < 1 + Real.exp (-2) := by linarith [Real.exp_pos (-2)]
    rw [show (2 : ℝ) * (1 / (1 + Real.exp (-2))) = 2 / (1 + Real.exp (-2)) by ring]
    calc 2 / (1 + Real.exp (-2)) < 2 / (1 + 1 / 8) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      _ = 16 / 9 := by norm_num
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have hper := condSel_fixed_s_exact_period2_eos (η := 3 / 5) (s := 2)
      (by norm_num) (by norm_num) (by linarith)
    rcases hper with ⟨hc₂_pos, hc₂_lt, h1, h2, hl1, hl2⟩
    refine ⟨_, _, hc₂_pos, hc₂_lt, h1, h2, ?_, ?_⟩
    · simpa [show (2 : ℝ) * 2 = 4 by norm_num] using hl1
    · simpa [show (2 : ℝ) * 2 = 4 by norm_num] using hl2
  · have hsilu3 : (2 : ℝ) < silu 3 := by
      unfold silu sigmoid
      have he3 : (2 : ℝ) < Real.exp 3 := lt_trans (by norm_num)
        (Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 3) |> lt_of_lt_of_le he2_lo)
      have hinv : Real.exp (-3) < 1 / 2 := by
        rw [Real.exp_neg]; exact (inv_lt_comm₀ (Real.exp_pos 3) (by norm_num)).mpr (by linarith)
      rw [show (3 : ℝ) * (1 / (1 + Real.exp (-3))) = 3 / (1 + Real.exp (-3)) by ring]
      calc (2 : ℝ) = 3 / (1 + 1 / 2) := by norm_num
        _ < 3 / (1 + Real.exp (-3)) :=
          div_lt_div_of_pos_left (by norm_num) (by linarith [Real.exp_pos (-3)]) (by linarith)
    exact (condSel_eos_exact_threshold_iff (η := 1 / 2) (s := 3) (by norm_num) (by norm_num)).2.2.mpr
      (by linarith)
  · intro c; left
    exact (condSel_eos_loss_floor (η := 1 / 2) (c := c) (s := 2)
      (by norm_num) (by norm_num) (by linarith)).2 (by norm_num) |>.2
  · have hr := swiglu_discrete_phase0_escape_one_step (η := 1 / 2) (c₀ := 1)
      (by norm_num) (by norm_num)
    have hw := swiglu_discrete_wrong_sign_one_step (η := 1 / 2) (c₀ := 1)
      (by norm_num) (by norm_num)
    have hα_lt : (1 : ℝ) ^ 2 * condSelAlpha (condSelGDStep (1 / 2) (1, 0)).2 < 2 := by
      have hs1 : (condSelGDStep (1 / 2) (1, 0)).2 = 1 / 8 := by linarith [hr.2.2.1]
      rw [hs1]; unfold condSelAlpha silu sigmoid
      have he_neg1 : Real.exp (-(1 / 8 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have he_neg2 : Real.exp (-2 * (1 / 8 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hs_le : (1 / 8 : ℝ) * (1 / (1 + Real.exp (-(1 / 8 : ℝ)))) ≤ 1 / 8 := by
        have hpos : (0 : ℝ) < Real.exp (-(1 / 8 : ℝ)) := Real.exp_pos _
        calc (1 / 8 : ℝ) * (1 / (1 + Real.exp (-(1 / 8 : ℝ))))
            ≤ (1 / 8 : ℝ) * 1 := mul_le_mul_of_nonneg_left
              (div_le_one_of_le₀ (by linarith) (by linarith)) (by norm_num)
          _ = 1 / 8 := mul_one _
      have hs_nn : 0 ≤ (1 / 8 : ℝ) * (1 / (1 + Real.exp (-(1 / 8 : ℝ)))) := by positivity
      nlinarith
    exact ⟨by linarith [hr.2.2.1], hr.2.2.2.2 hα_lt, by linarith [hw.2.2.1], hw.2.2.2.2⟩

end TheoryLab.NNSubRiemannian.A53SwiGLUDiscrete
