import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M53DegreePNFAAndDispersion

/-!
# M55 (`M-2` | Dynamic Quadratic-Net Upgrade of `M53`):
# Unconditional Global Forward-Time Picard–Lindelöf Well-Posedness,
# Exact Row-Gram Orthogonality ODE, `O(d)`-Frame-Aligned Dynamic `e^{-2λt}` NFA Decay,
# Sharp Non-Invariance Counterexample, and `1/m` Shared-Axis NFA Law

Directly closes the top open gaps of `FRAMEWORK.md` **`M-2`** (*"dynamic orthogonality/balance
invariance & ODE existence, non-orthogonal coupled quadratic trajectories"*), upgrading
`M53.quad_orth_coercive_nfa_decay` from `CONDITIONAL` to **`FULL_TARGET`**:

1. **Unconditional Global Forward-Time Picard–Lindelöf Well-Posedness
   (`quad_regMSE_gf_exists_unique_forward`)**:
   For ALL `m, d, N : ℕ`, ALL `λ > 0`, ALL `X, y`, and ALL initializations `(a₀, W₀)`
   (zero orthogonality, whitening, or balance hypotheses):
   - Proves explicit polynomial norm & Lipschitz constants on `closedBall 0 R`.
   - Applies Mathlib's `IsPicardLindelof.of_time_independent` + `Nat.rec` gluing with
     coercive energy trapping `L_λ(t) ≤ L_λ(0) = E₀`, `‖a(t)‖₂² + ‖W(t)‖_F² ≤ 2 E₀ / λ`.
   - Establishes a **UNIQUE** global trajectory `(a, W)` on `[0, ∞)` with genuine `HasDerivAt`
     for ALL `t > 0` (`HasDerivWithinAt` on `Ici 0` at `t = 0`), nonincreasing `regMSE`,
     and unconditional exact `1 : 2` balance decay
     `degImb 2 (a t) (W t) j = e^{-2 λ t} degImb 2 (a 0) (W 0) j` for ALL `t ≥ 0`!

2. **Exact Row-Gram Coupling ODE & `O(d)` Equivariance
   (`quadResMat`, `quad_gram_hasDerivAt`, `quad_field_orth_equivariant`,
   `quad_regMSE_orth_traj`)**:
   - Rewrites `Ẇ = diag(a) W U - λ W` where `U = ∑_α (y_α - f_α) x_α x_αᵀ ∈ Sym(d)`.
   - Proves exact row-Gram dynamics
     `d/dt (w_{j₁}ᵀ w_{j₂}) = (a_{j₁} + a_{j₂})(w_{j₁}ᵀ U w_{j₂}) - 2 λ (w_{j₁}ᵀ w_{j₂})`.
   - Proves exact `O(d)` equivariance under `(X, W) ↦ (Qᵀ X, W Q)` for any `Q ∈ O(d)`.

3. **Unconditional Discharged `e^{-2λt}` NFA Decay on `O(d)`-Frame-Aligned Data
   (`quad_aligned_uncond_nfa_decay`)**:
   For ANY `Q ∈ O(d)`, ANY whitened `Q`-frame-aligned dataset `X` (each column of `Qᵀ X`
   supported on one coordinate), ANY `λ > 0`, and ANY `(a₀, W₀)` whose rows lie along distinct
   frame axes `ι : Fin m → Fin d` (zero balance assumption, ZERO `hE`/`ha`/`hW`/`horth`!):
   - Solves the restricted ODE inside the closed disjoint-support subspace and transfers
     invariance to the unique full-space trajectory via full-space uniqueness!
   - Discharges ALL hypotheses of `M53.quad_orth_coercive_nfa_decay` on `[0, T]` for every `T ≥ 0`,
     yielding **`‖2 AGOP(t) - M₁(t)³‖_F ≤ e^{-2 λ t} (2 E₀ / λ)² C₀` for ALL `t ≥ 0`**.

4. **Exact Sharp Obstruction (`quad_orth_not_invariant_counterexample`)**:
   On whitened `X = √2 I₂, y = ![2, 0]`, from exact `1 : 2`-balanced orthogonal init
   `a₀ = ![1, 1], W₀ = ![![1, 1], ![-1, 1]]` (`degImb 2 = 0`, `W₀ W₀ᵀ = 2 I₂`), for ALL `λ > 0`:
   the unique global trajectory satisfies `d/dt (w₀ᵀ w₁)|_{t=0} = -8 ≠ 0`, immediately leaving
   the orthogonal manifold (`∃ δ > 0, ∀ t ∈ (0, δ), (W t * (W t)ᵀ) 0 1 < 0`), proving `M53`'s
   `horth` hypothesis cannot be dropped even on whitened data!

5. **Non-Orthogonal Shared-Axis `1/m` NFA Law & Dynamic Decay
   (`quad_dup_axis_nfa_law`, `quad_dup_axis_dynamic_nfa_decay`)**:
   When all `m ≥ 1` neurons share the same initialization `(α₀, w₀)` on ANY whitened dataset
   `Σ_X = I_d` (zero alignment hypothesis!), the unique global trajectory preserves identical
   neurons forever and satisfies **`‖2 AGOP(t) - (1 / m) • M₁(t)³‖_F ≤ e^{-2λt} (2 E₀ / λ)² |c₀|`**
   for ALL `t ≥ 0`, refuting `2 AGOP = M₁³` whenever `m ≥ 2` and `w₀ ≠ 0`.

6. **Concrete `m = 2, d = 2, N = 2` Witness (`m55_quad_dynamic_nfa_witness`)**:
   Packages the unconditional unbalanced aligned trajectory (`C₀ = 7`), the whitened balanced
   orthogonality-breaking counterexample (`-8 < 0`), and the `m = 2` shared-axis `1/2` gap
   (`2 AGOP = (1/2) M₁³ ≠ M₁³`).
-/

open scoped BigOperators Matrix NNReal Matrix.Norms.Elementwise
open Set Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.M31
open TheoryLab.NNSubRiemannian.M36
open TheoryLab.NNSubRiemannian.M53DegreePNFA

namespace TheoryLab.NNSubRiemannian.M55QuadNetDynamicNFA

/-! ### 1. State Space, Polynomial Vector Field, Energy Trapping & Lipschitz Bounds -/

/-- Joint parameter state `(a, W)` for a width-`m`, dim-`d` two-layer quadratic network. -/
abbrev QuadState (m d : ℕ) := (Fin m → ℝ) × Matrix (Fin m) (Fin d) ℝ

/-- Symmetric data-residual matrix `U = ∑_α (y_α - f_α) x_α x_αᵀ`. -/
noncomputable def quadResMat {m d N : ℕ} (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k₁ k₂ =>
    ∑ α : Fin N, (y α - nlEval (powAct 2) a W X α) * X k₁ α * X k₂ α

/-- Autonomous regularized-MSE gradient-flow vector field for `σ₂(z) = z² / 2`. -/
noncomputable def quadField {m d N : ℕ} (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ) (st : QuadState m d) : QuadState m d :=
  let u : Fin N → ℝ := fun α => y α - nlEval (powAct 2) st.1 st.2 X α
  (fun j => -lam * st.1 j + ∑ α : Fin N, u α * powAct 2 (nlPreAct st.2 X j α),
   Matrix.of fun j k => -lam * st.2 j k + nlHorizW (powAct 2) st.1 st.2 X u j k)

lemma powAct2_eq (z : ℝ) : powAct 2 z = z ^ 2 / 2 := by
  unfold powAct; norm_num [Nat.factorial]

lemma deriv_powAct2_eq (z : ℝ) : deriv (powAct 2) z = z := by
  rw [deriv_powAct (by decide : 1 ≤ 2)]; unfold powAct; norm_num [Nat.factorial]

lemma nlHorizW_powAct2_eq_mul {m d N : ℕ} (a : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ)
    (j : Fin m) (k : Fin d) :
    nlHorizW (powAct 2) a W X (fun α => y α - nlEval (powAct 2) a W X α) j k =
      (Matrix.diagonal a * W * quadResMat X y a W) j k := by
  unfold nlHorizW nlPreAct quadResMat
  simp only [deriv_powAct2_eq, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  calc a j * ∑ α : Fin N, (y α - nlEval (powAct 2) a W X α) *
          (∑ r : Fin d, W j r * X r α) * X k α
      = ∑ α : Fin N, ∑ r : Fin d,
          a j * W j r * ((y α - nlEval (powAct 2) a W X α) * X r α * X k α) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ r : Fin d, ∑ α : Fin N,
          a j * W j r * ((y α - nlEval (powAct 2) a W X α) * X r α * X k α) := Finset.sum_comm
    _ = ∑ r : Fin d, a j * W j r *
          ∑ α : Fin N, (y α - nlEval (powAct 2) a W X α) * X r α * X k α := by
        exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm

lemma quadField_snd_eq {m d N : ℕ} (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ) (st : QuadState m d) :
    (quadField lam X y st).2 =
      Matrix.diagonal st.1 * st.2 * quadResMat X y st.1 st.2 - lam • st.2 := by
  ext j k
  change -lam * st.2 j k +
    nlHorizW (powAct 2) st.1 st.2 X (fun α => y α - nlEval (powAct 2) st.1 st.2 X α) j k = _
  rw [nlHorizW_powAct2_eq_mul]; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma norm_state_le_iff {m d : ℕ} {st : QuadState m d} {R : ℝ} (hR : 0 ≤ R) :
    ‖st‖ ≤ R ↔ (∀ j : Fin m, |st.1 j| ≤ R) ∧ (∀ j : Fin m, ∀ k : Fin d, |st.2 j k| ≤ R) := by
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hR, Matrix.norm_le_iff hR]
  constructor
  · rintro ⟨ha, hW⟩
    exact ⟨fun j => by simpa [Real.norm_eq_abs] using ha j,
      fun j k => by simpa [Real.norm_eq_abs] using hW j k⟩
  · rintro ⟨ha, hW⟩
    exact ⟨fun j => by simpa [Real.norm_eq_abs] using ha j,
      fun j k => by simpa [Real.norm_eq_abs] using hW j k⟩

private lemma hasDerivAt_mat_apply {m d : ℕ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {W' : Matrix (Fin m) (Fin d) ℝ} {t : ℝ}
    (h : HasDerivAt W W' t) (j : Fin m) (k : Fin d) :
    HasDerivAt (fun s => W s j k) (W' j k) t := by
  let L : Matrix (Fin m) (Fin d) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A => A j k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun A => by simpa [one_mul] using (Matrix.norm_le_iff (norm_nonneg A)).mp le_rfl j k)
  exact L.hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivWithinAt_mat_apply {m d : ℕ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {W' : Matrix (Fin m) (Fin d) ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt W W' s t) (j : Fin m) (k : Fin d) :
    HasDerivWithinAt (fun τ => W τ j k) (W' j k) s t := by
  let L : Matrix (Fin m) (Fin d) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A => A j k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun A => by simpa [one_mul] using (Matrix.norm_le_iff (norm_nonneg A)).mp le_rfl j k)
  exact L.hasFDerivAt.comp_hasDerivWithinAt t h

private lemma hasDerivWithinAt_mat_of_entries {m d : ℕ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {W' : Matrix (Fin m) (Fin d) ℝ} {s : Set ℝ} {t : ℝ}
    (h : ∀ j : Fin m, ∀ k : Fin d, HasDerivWithinAt (fun τ => W τ j k) (W' j k) s t) :
    HasDerivWithinAt W W' s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcoord : ∀ p : Fin m × Fin d,
      ∀ᶠ x in nhdsWithin t (s \ {t}), |slope (fun τ => W τ p.1 p.2) t x - W' p.1 p.2| < ε := by
    intro p
    have ht := (Metric.tendsto_nhds.mp (hasDerivWithinAt_iff_tendsto_slope.mp (h p.1 p.2))) ε hε
    simpa [Real.dist_eq] using ht
  have hall : ∀ᶠ x in nhdsWithin t (s \ {t}),
      ∀ p : Fin m × Fin d, |slope (fun τ => W τ p.1 p.2) t x - W' p.1 p.2| < ε :=
    Filter.eventually_all.mpr hcoord
  filter_upwards [hall] with x hx
  rw [dist_eq_norm, Matrix.norm_lt_iff hε]
  intro j k
  simpa [Real.norm_eq_abs, slope_def_module, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    slope_def_field, div_eq_inv_mul] using hx (j, k)

private lemma norm_sq_le_sum_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ Real.sqrt (∑ j : ι, v j ^ 2) := by
  have h1 : v i ^ 2 ≤ ∑ j : ι, v j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq_eq_abs] at h2

private lemma norm_state_le_of_regMSE {m d N : ℕ} {lam E₀ : ℝ} (hlam : 0 < lam)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ) (st : QuadState m d)
    (hE : regMSE (powAct 2) lam X y st.1 st.2 ≤ E₀) :
    ‖st‖ ≤ Real.sqrt (2 * E₀ / lam) := by
  have hbd := regMSE_coercive_weight_bounds (powAct 2) hlam X y st.1 st.2 hE
  have hE0_nn : 0 ≤ E₀ := le_trans (by
    unfold regMSE
    exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)))) hE
  rw [norm_state_le_iff (Real.sqrt_nonneg _)]
  refine ⟨fun j => (norm_sq_le_sum_sq st.1 j).trans (Real.sqrt_le_sqrt hbd.1), fun j k => ?_⟩
  have h1 : st.2 j k ^ 2 ≤ frobNorm st.2 ^ 2 := by
    rw [frobNorm_sq_eq_sum]
    exact (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have h2 := Real.sqrt_le_sqrt (h1.trans hbd.2.1)
  rwa [Real.sqrt_sq_eq_abs] at h2

private lemma hasDerivWithinAt_glue_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g f' g' : ℝ → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hmatch : f b = g b) (hf'b : f' b = g' b)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hg : ∀ t ∈ Icc b c, HasDerivWithinAt g (g' t) (Icc b c) t) :
    let h : ℝ → E := fun t => if t ≤ b then f t else g t
    ∀ t ∈ Icc a c, HasDerivWithinAt h (if t ≤ b then f' t else g' t) (Icc a c) t := by
  intro h t ht
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · simp only [hlt.le, ↓reduceIte]
    have hf_ac : HasDerivWithinAt f (f' t) (Icc a c) t :=
      (hf t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with x hx hxc
        exact ⟨hxc.1, hx.le⟩)
    exact hf_ac.congr_of_eventuallyEq (by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with x hx
      simp [h, (mem_Iio.mp hx).le]) (by simp [h, hlt.le])
  · simp only [le_refl, ↓reduceIte]
    have h1 : HasDerivWithinAt h (f' t) (Icc a t) t :=
      (hf t ⟨hab, le_rfl⟩).congr (fun x hx => by simp [h, hx.2]) (by simp [h])
    have h2 : HasDerivWithinAt h (f' t) (Icc t c) t := by
      rw [hf'b]
      refine (hg t ⟨le_rfl, hbc⟩).congr (fun x hx => ?_) (by simp [h, hmatch])
      by_cases hxb : x ≤ t
      · have : x = t := le_antisymm hxb hx.1; subst this; simp [h, hmatch]
      · simp [h, hxb]
    simpa [Icc_union_Icc_eq_Icc hab hbc] using h1.union h2
  · simp only [not_le.mpr hgt, ↓reduceIte]
    have hg_ac : HasDerivWithinAt g (g' t) (Icc a c) t :=
      (hg t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt), self_mem_nhdsWithin] with x hx hxc
        exact ⟨hx.le, hxc.2⟩)
    exact hg_ac.congr_of_eventuallyEq (by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with x hx
      simp [h, not_le.mpr (mem_Ioi.mp hx)]) (by simp [h, not_le.mpr hgt])

private def xSum {d N : ℕ} (X : Matrix (Fin d) (Fin N) ℝ) : ℝ :=
  ∑ k : Fin d, ∑ α : Fin N, |X k α|

private def ySum {N : ℕ} (y : Fin N → ℝ) : ℝ := ∑ α : Fin N, |y α|

private lemma xSum_nonneg {d N : ℕ} (X : Matrix (Fin d) (Fin N) ℝ) : 0 ≤ xSum X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma ySum_nonneg {N : ℕ} (y : Fin N → ℝ) : 0 ≤ ySum y :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma abs_X_le_xSum {d N : ℕ} (X : Matrix (Fin d) (Fin N) ℝ) (k : Fin d) (α : Fin N) :
    |X k α| ≤ xSum X := by
  unfold xSum
  exact (Finset.single_le_sum (f := fun α' => |X k α'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ α)).trans
    (Finset.single_le_sum (f := fun k' => ∑ α' : Fin N, |X k' α'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))

private lemma abs_y_le_ySum {N : ℕ} (y : Fin N → ℝ) (α : Fin N) : |y α| ≤ ySum y := by
  unfold ySum
  exact Finset.single_le_sum (f := fun α' => |y α'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ α)

private lemma abs_preAct_le {m d N : ℕ} {X : Matrix (Fin d) (Fin N) ℝ} {st : QuadState m d}
    {R : ℝ} (hR : 0 ≤ R) (hst : ‖st‖ ≤ R) (j : Fin m) (α : Fin N) :
    |nlPreAct st.2 X j α| ≤ R * xSum X := by
  have hW := ((norm_state_le_iff hR).mp hst).2
  unfold nlPreAct; change |∑ k : Fin d, st.2 j k * X k α| ≤ R * xSum X
  calc |∑ k : Fin d, st.2 j k * X k α|
      ≤ ∑ k : Fin d, |st.2 j k * X k α| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin d, |st.2 j k| * |X k α| := Finset.sum_congr rfl fun _ _ => abs_mul _ _
    _ ≤ ∑ k : Fin d, R * ∑ α' : Fin N, |X k α'| := Finset.sum_le_sum fun k _ =>
        mul_le_mul (hW j k)
          (Finset.single_le_sum (f := fun α' => |X k α'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ α))
          (abs_nonneg _) hR
    _ = R * xSum X := by rw [← Finset.mul_sum]; rfl

private lemma abs_preAct_sub_le {m d N : ℕ} {X : Matrix (Fin d) (Fin N) ℝ}
    {st st' : QuadState m d} (j : Fin m) (α : Fin N) :
    |nlPreAct st.2 X j α - nlPreAct st'.2 X j α| ≤ ‖st - st'‖ * xSum X := by
  have hW := ((norm_state_le_iff (norm_nonneg (st - st'))).mp le_rfl).2
  unfold nlPreAct
  have heq : (st.2 * X) j α - (st'.2 * X) j α = ∑ k : Fin d, (st.2 j k - st'.2 j k) * X k α := by
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, sub_mul]
  rw [heq]
  calc |∑ k : Fin d, (st.2 j k - st'.2 j k) * X k α|
      ≤ ∑ k : Fin d, |(st.2 j k - st'.2 j k) * X k α| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin d, |st.2 j k - st'.2 j k| * |X k α| := Finset.sum_congr rfl fun _ _ => abs_mul _ _
    _ ≤ ∑ k : Fin d, ‖st - st'‖ * ∑ α' : Fin N, |X k α'| := Finset.sum_le_sum fun k _ =>
        mul_le_mul (hW j k)
          (Finset.single_le_sum (f := fun α' => |X k α'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ α))
          (abs_nonneg _) (norm_nonneg _)
    _ = ‖st - st'‖ * xSum X := by rw [← Finset.mul_sum]; rfl

private noncomputable def quadFieldBd (m N : ℕ) (lam xs ys R : ℝ) : ℝ :=
  let ubd := ys + (m : ℝ) * R ^ 3 * xs ^ 2 / 2
  |lam| * R + (N : ℝ) * ubd * (R ^ 2 * xs ^ 2 / 2) + (N : ℝ) * ubd * R ^ 2 * xs ^ 2

private noncomputable def quadFieldLip (m N : ℕ) (lam xs ys R : ℝ) : ℝ :=
  let ubd := ys + (m : ℝ) * R ^ 3 * xs ^ 2 / 2
  let ulip := (3 / 2 : ℝ) * (m : ℝ) * R ^ 2 * xs ^ 2
  |lam| + (N : ℝ) * (ulip * (R ^ 2 * xs ^ 2 / 2) + ubd * (R * xs ^ 2)) +
    (N : ℝ) * xs ^ 2 * (ubd * R + R * (ulip * R + ubd))

private lemma quadField_norm_le_closedBall {m d N : ℕ} (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ) {R : ℝ} (hR : 0 ≤ R)
    {st : QuadState m d} (hst : st ∈ Metric.closedBall (0 : QuadState m d) R) :
    ‖quadField lam X y st‖ ≤ quadFieldBd m N lam (xSum X) (ySum y) R := by
  have hsn : ‖st‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hst
  have ⟨ha, hW⟩ := (norm_state_le_iff hR).mp hsn
  set xs := xSum X; set ys := ySum y
  have hxs : 0 ≤ xs := xSum_nonneg X
  have hys : 0 ≤ ys := ySum_nonneg y
  set ubd := ys + (m : ℝ) * R ^ 3 * xs ^ 2 / 2
  have hubd_nn : 0 ≤ ubd := by dsimp only [ubd]; positivity
  have hu : ∀ α : Fin N, |y α - nlEval (powAct 2) st.1 st.2 X α| ≤ ubd := fun α => by
    have hf : |nlEval (powAct 2) st.1 st.2 X α| ≤ (m : ℝ) * R ^ 3 * xs ^ 2 / 2 := by
      unfold nlEval
      calc |∑ j : Fin m, st.1 j * powAct 2 (nlPreAct st.2 X j α)|
          ≤ ∑ j : Fin m, |st.1 j| * |powAct 2 (nlPreAct st.2 X j α)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
        _ ≤ ∑ _j : Fin m, R * ((R * xs) ^ 2 / 2) := Finset.sum_le_sum fun j _ => by
            refine mul_le_mul (ha j) ?_ (abs_nonneg _) hR
            rw [powAct2_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
            exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (abs_preAct_le hR hsn j α) 2) (by norm_num)
        _ = (m : ℝ) * R ^ 3 * xs ^ 2 / 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact (abs_sub _ _).trans (add_le_add (abs_y_le_ySum y α) hf)
  have hbd_nn : 0 ≤ quadFieldBd m N lam xs ys R := by
    unfold quadFieldBd; dsimp only; positivity
  rw [norm_state_le_iff hbd_nn]
  refine ⟨fun j => ?_, fun j k => ?_⟩
  · change |-lam * st.1 j + ∑ α : Fin N,
      (y α - nlEval (powAct 2) st.1 st.2 X α) * powAct 2 (nlPreAct st.2 X j α)| ≤ _
    have h1 : |-lam * st.1 j| ≤ |lam| * R := by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (ha j) (abs_nonneg _)
    have h2 : |∑ α : Fin N,
        (y α - nlEval (powAct 2) st.1 st.2 X α) * powAct 2 (nlPreAct st.2 X j α)| ≤
        (N : ℝ) * ubd * (R ^ 2 * xs ^ 2 / 2) := by
      calc _ ≤ ∑ α : Fin N, |y α - nlEval (powAct 2) st.1 st.2 X α| *
              |powAct 2 (nlPreAct st.2 X j α)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
        _ ≤ ∑ _α : Fin N, ubd * ((R * xs) ^ 2 / 2) := Finset.sum_le_sum fun α _ => by
            refine mul_le_mul (hu α) ?_ (abs_nonneg _) hubd_nn
            rw [powAct2_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
            exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (abs_preAct_le hR hsn j α) 2) (by norm_num)
        _ = (N : ℝ) * ubd * (R ^ 2 * xs ^ 2 / 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hextra : 0 ≤ (N : ℝ) * ubd * R ^ 2 * xs ^ 2 := by positivity
    exact (abs_add_le _ _).trans (by
      show _ ≤ |lam| * R + (N : ℝ) * ubd * (R ^ 2 * xs ^ 2 / 2) + (N : ℝ) * ubd * R ^ 2 * xs ^ 2
      linarith)
  · change |-lam * st.2 j k + nlHorizW (powAct 2) st.1 st.2 X
      (fun α => y α - nlEval (powAct 2) st.1 st.2 X α) j k| ≤ _
    have h1 : |-lam * st.2 j k| ≤ |lam| * R := by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hW j k) (abs_nonneg _)
    have h2 : |nlHorizW (powAct 2) st.1 st.2 X
        (fun α => y α - nlEval (powAct 2) st.1 st.2 X α) j k| ≤
        (N : ℝ) * ubd * R ^ 2 * xs ^ 2 := by
      unfold nlHorizW; simp only [deriv_powAct2_eq]
      rw [abs_mul]
      calc |st.1 j| * |∑ α : Fin N, (y α - nlEval (powAct 2) st.1 st.2 X α) *
              nlPreAct st.2 X j α * X k α|
          ≤ R * ∑ α : Fin N, |y α - nlEval (powAct 2) st.1 st.2 X α| *
              |nlPreAct st.2 X j α| * |X k α| :=
            mul_le_mul (ha j)
              ((Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun _ _ => by rw [abs_mul, abs_mul]))
              (abs_nonneg _) hR
        _ ≤ R * ∑ _α : Fin N, ubd * (R * xs) * xs :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ =>
              mul_le_mul (mul_le_mul (hu α) (abs_preAct_le hR hsn j α) (abs_nonneg _) hubd_nn)
                (abs_X_le_xSum X k α) (abs_nonneg _) (by positivity)) hR
        _ = (N : ℝ) * ubd * R ^ 2 * xs ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hextra : 0 ≤ (N : ℝ) * ubd * (R ^ 2 * xs ^ 2 / 2) := by positivity
    exact (abs_add_le _ _).trans (by
      show _ ≤ |lam| * R + (N : ℝ) * ubd * (R ^ 2 * xs ^ 2 / 2) + (N : ℝ) * ubd * R ^ 2 * xs ^ 2
      linarith)

private lemma quadField_lipschitzOnWith_closedBall {m d N : ℕ} (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith ⟨quadFieldLip m N lam (xSum X) (ySum y) R,
        by unfold quadFieldLip; dsimp only; have := xSum_nonneg X; have := ySum_nonneg y; positivity⟩
      (quadField (m := m) lam X y) (Metric.closedBall 0 R) := by
  set xs := xSum X; set ys := ySum y
  have hxs : 0 ≤ xs := xSum_nonneg X
  have hys : 0 ≤ ys := ySum_nonneg y
  set ubd := ys + (m : ℝ) * R ^ 3 * xs ^ 2 / 2
  set ulip := (3 / 2 : ℝ) * (m : ℝ) * R ^ 2 * xs ^ 2
  have hubd_nn : 0 ≤ ubd := by dsimp only [ubd]; positivity
  have hulip_nn : 0 ≤ ulip := by dsimp only [ulip]; positivity
  refine LipschitzOnWith.of_dist_le_mul fun st hst st' hst' => ?_
  have hsn : ‖st‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hst
  have hsn' : ‖st'‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hst'
  have ⟨ha, hW⟩ := (norm_state_le_iff hR).mp hsn
  have ⟨ha', _⟩ := (norm_state_le_iff hR).mp hsn'
  have ⟨hda, hdW⟩ := (norm_state_le_iff (norm_nonneg (st - st'))).mp le_rfl
  rw [dist_eq_norm, dist_eq_norm]
  set δ := ‖st - st'‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have hpow_diff : ∀ j α,
      |powAct 2 (nlPreAct st.2 X j α) - powAct 2 (nlPreAct st'.2 X j α)| ≤ R * xs ^ 2 * δ :=
    fun j α => by
      set z := nlPreAct st.2 X j α; set z' := nlPreAct st'.2 X j α
      have hz := abs_preAct_le (X := X) hR hsn j α
      have hz' := abs_preAct_le (X := X) hR hsn' j α
      have hdz := abs_preAct_sub_le (X := X) (st := st) (st' := st') j α
      rw [powAct2_eq, powAct2_eq, show z ^ 2 / 2 - z' ^ 2 / 2 = (z - z') * (z + z') / 2 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
      have hadd : |z + z'| ≤ 2 * R * xs := (abs_add_le z z').trans (by linarith)
      have hmul : |z - z'| * |z + z'| ≤ (δ * xs) * (2 * R * xs) :=
        mul_le_mul hdz hadd (abs_nonneg _) (mul_nonneg hδ hxs)
      have hring : (δ * xs) * (2 * R * xs) = 2 * (R * xs ^ 2 * δ) := by ring
      linarith
  have hu : ∀ α : Fin N, |y α - nlEval (powAct 2) st.1 st.2 X α| ≤ ubd := fun α => by
    have hf : |nlEval (powAct 2) st.1 st.2 X α| ≤ (m : ℝ) * R ^ 3 * xs ^ 2 / 2 := by
      unfold nlEval
      calc _ ≤ ∑ j : Fin m, |st.1 j| * |powAct 2 (nlPreAct st.2 X j α)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
        _ ≤ ∑ _j : Fin m, R * ((R * xs) ^ 2 / 2) := Finset.sum_le_sum fun j _ => by
            refine mul_le_mul (ha j) ?_ (abs_nonneg _) hR
            rw [powAct2_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
            exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (abs_preAct_le (X := X) hR hsn j α) 2) (by norm_num)
        _ = (m : ℝ) * R ^ 3 * xs ^ 2 / 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact (abs_sub _ _).trans (add_le_add (abs_y_le_ySum y α) hf)
  have hu' : ∀ α : Fin N, |y α - nlEval (powAct 2) st'.1 st'.2 X α| ≤ ubd := fun α => by
    have hf : |nlEval (powAct 2) st'.1 st'.2 X α| ≤ (m : ℝ) * R ^ 3 * xs ^ 2 / 2 := by
      unfold nlEval
      calc _ ≤ ∑ j : Fin m, |st'.1 j| * |powAct 2 (nlPreAct st'.2 X j α)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
        _ ≤ ∑ _j : Fin m, R * ((R * xs) ^ 2 / 2) := Finset.sum_le_sum fun j _ => by
            refine mul_le_mul (ha' j) ?_ (abs_nonneg _) hR
            rw [powAct2_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
            exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (abs_preAct_le (X := X) hR hsn' j α) 2) (by norm_num)
        _ = (m : ℝ) * R ^ 3 * xs ^ 2 / 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact (abs_sub _ _).trans (add_le_add (abs_y_le_ySum y α) hf)
  have hdu : ∀ α : Fin N,
      |(y α - nlEval (powAct 2) st.1 st.2 X α) - (y α - nlEval (powAct 2) st'.1 st'.2 X α)| ≤
        ulip * δ := fun α => by
    have heq : (y α - nlEval (powAct 2) st.1 st.2 X α) -
        (y α - nlEval (powAct 2) st'.1 st'.2 X α) =
        ∑ j : Fin m, ((st'.1 j - st.1 j) * powAct 2 (nlPreAct st.2 X j α) +
          st'.1 j * (powAct 2 (nlPreAct st'.2 X j α) - powAct 2 (nlPreAct st.2 X j α))) := by
      unfold nlEval
      have : (y α - ∑ j, st.1 j * powAct 2 (nlPreAct st.2 X j α)) -
          (y α - ∑ j, st'.1 j * powAct 2 (nlPreAct st'.2 X j α)) =
          ∑ j, (st'.1 j * powAct 2 (nlPreAct st'.2 X j α) -
            st.1 j * powAct 2 (nlPreAct st.2 X j α)) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [this]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]
    calc _ ≤ ∑ j : Fin m, (|st'.1 j - st.1 j| * |powAct 2 (nlPreAct st.2 X j α)| +
            |st'.1 j| * |powAct 2 (nlPreAct st'.2 X j α) - powAct 2 (nlPreAct st.2 X j α)|) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul]))
      _ ≤ ∑ _j : Fin m, (δ * ((R * xs) ^ 2 / 2) + R * (R * xs ^ 2 * δ)) :=
          Finset.sum_le_sum fun j _ => add_le_add
            (mul_le_mul (by rw [abs_sub_comm]; exact hda j)
              (by rw [powAct2_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
                  exact div_le_div_of_nonneg_right
                    (pow_le_pow_left₀ (abs_nonneg _) (abs_preAct_le (X := X) hR hsn j α) 2) (by norm_num))
              (abs_nonneg _) hδ)
            (mul_le_mul (ha' j)
              (by rw [abs_sub_comm]; exact hpow_diff j α) (abs_nonneg _) hR)
      _ = ulip * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [ulip]; ring
  have hlip_nn : 0 ≤ quadFieldLip m N lam xs ys R := by unfold quadFieldLip; dsimp only; positivity
  change ‖quadField lam X y st - quadField lam X y st'‖ ≤ quadFieldLip m N lam xs ys R * δ
  rw [norm_state_le_iff (mul_nonneg hlip_nn hδ)]
  refine ⟨fun j => ?_, fun j k => ?_⟩
  · change |(-lam * st.1 j + ∑ α : Fin N,
        (y α - nlEval (powAct 2) st.1 st.2 X α) * powAct 2 (nlPreAct st.2 X j α)) -
      (-lam * st'.1 j + ∑ α : Fin N,
        (y α - nlEval (powAct 2) st'.1 st'.2 X α) * powAct 2 (nlPreAct st'.2 X j α))| ≤ _
    have hsplit : (-lam * st.1 j + ∑ α : Fin N,
          (y α - nlEval (powAct 2) st.1 st.2 X α) * powAct 2 (nlPreAct st.2 X j α)) -
        (-lam * st'.1 j + ∑ α : Fin N,
          (y α - nlEval (powAct 2) st'.1 st'.2 X α) * powAct 2 (nlPreAct st'.2 X j α)) =
        -lam * (st.1 j - st'.1 j) + ∑ α : Fin N,
          (((y α - nlEval (powAct 2) st.1 st.2 X α) -
              (y α - nlEval (powAct 2) st'.1 st'.2 X α)) * powAct 2 (nlPreAct st.2 X j α) +
            (y α - nlEval (powAct 2) st'.1 st'.2 X α) *
              (powAct 2 (nlPreAct st.2 X j α) - powAct 2 (nlPreAct st'.2 X j α))) := by
      have : ∑ α : Fin N, (y α - nlEval (powAct 2) st.1 st.2 X α) * powAct 2 (nlPreAct st.2 X j α) -
          ∑ α : Fin N, (y α - nlEval (powAct 2) st'.1 st'.2 X α) * powAct 2 (nlPreAct st'.2 X j α) =
          ∑ α : Fin N, ((y α - nlEval (powAct 2) st.1 st.2 X α) * powAct 2 (nlPreAct st.2 X j α) -
            (y α - nlEval (powAct 2) st'.1 st'.2 X α) * powAct 2 (nlPreAct st'.2 X j α)) :=
        (Finset.sum_sub_distrib ..).symm
      calc _ = -lam * (st.1 j - st'.1 j) +
            (∑ α, (y α - nlEval (powAct 2) st.1 st.2 X α) * powAct 2 (nlPreAct st.2 X j α) -
             ∑ α, (y α - nlEval (powAct 2) st'.1 st'.2 X α) * powAct 2 (nlPreAct st'.2 X j α)) := by ring
        _ = _ := by rw [this]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]
    have h1 : |-lam * (st.1 j - st'.1 j)| ≤ |lam| * δ := by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hda j) (abs_nonneg _)
    have h2 : |∑ α : Fin N, (((y α - nlEval (powAct 2) st.1 st.2 X α) -
          (y α - nlEval (powAct 2) st'.1 st'.2 X α)) * powAct 2 (nlPreAct st.2 X j α) +
        (y α - nlEval (powAct 2) st'.1 st'.2 X α) *
          (powAct 2 (nlPreAct st.2 X j α) - powAct 2 (nlPreAct st'.2 X j α)))| ≤
        (N : ℝ) * (ulip * (R ^ 2 * xs ^ 2 / 2) + ubd * (R * xs ^ 2)) * δ := by
      calc _ ≤ ∑ α : Fin N,
              (|(y α - nlEval (powAct 2) st.1 st.2 X α) -
                (y α - nlEval (powAct 2) st'.1 st'.2 X α)| * |powAct 2 (nlPreAct st.2 X j α)| +
               |y α - nlEval (powAct 2) st'.1 st'.2 X α| *
                |powAct 2 (nlPreAct st.2 X j α) - powAct 2 (nlPreAct st'.2 X j α)|) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
              (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul]))
        _ ≤ ∑ _α : Fin N, (ulip * δ * ((R * xs) ^ 2 / 2) + ubd * (R * xs ^ 2 * δ)) :=
            Finset.sum_le_sum fun α _ => add_le_add
              (mul_le_mul (hdu α)
                (by rw [powAct2_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
                    exact div_le_div_of_nonneg_right
                      (pow_le_pow_left₀ (abs_nonneg _) (abs_preAct_le (X := X) hR hsn j α) 2) (by norm_num))
                (abs_nonneg _) (mul_nonneg hulip_nn hδ))
              (mul_le_mul (hu' α) (hpow_diff j α) (abs_nonneg _) hubd_nn)
        _ = (N : ℝ) * (ulip * (R ^ 2 * xs ^ 2 / 2) + ubd * (R * xs ^ 2)) * δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hextra : 0 ≤ (N : ℝ) * xs ^ 2 * (ubd * R + R * (ulip * R + ubd)) * δ := by positivity
    exact (abs_add_le _ _).trans (by
      show _ ≤ (|lam| + (N : ℝ) * (ulip * (R ^ 2 * xs ^ 2 / 2) + ubd * (R * xs ^ 2)) +
        (N : ℝ) * xs ^ 2 * (ubd * R + R * (ulip * R + ubd))) * δ
      linarith)
  · change |(-lam * st.2 j k + nlHorizW (powAct 2) st.1 st.2 X
        (fun α => y α - nlEval (powAct 2) st.1 st.2 X α) j k) -
      (-lam * st'.2 j k + nlHorizW (powAct 2) st'.1 st'.2 X
        (fun α => y α - nlEval (powAct 2) st'.1 st'.2 X α) j k)| ≤ _
    have h1 : |-lam * (st.2 j k - st'.2 j k)| ≤ |lam| * δ := by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hdW j k) (abs_nonneg _)
    have hsplit : (-lam * st.2 j k + nlHorizW (powAct 2) st.1 st.2 X
          (fun α => y α - nlEval (powAct 2) st.1 st.2 X α) j k) -
        (-lam * st'.2 j k + nlHorizW (powAct 2) st'.1 st'.2 X
          (fun α => y α - nlEval (powAct 2) st'.1 st'.2 X α) j k) =
        -lam * (st.2 j k - st'.2 j k) + ∑ α : Fin N, X k α *
          ((st.1 j - st'.1 j) * (y α - nlEval (powAct 2) st.1 st.2 X α) * nlPreAct st.2 X j α +
            st'.1 j * ((y α - nlEval (powAct 2) st.1 st.2 X α) -
              (y α - nlEval (powAct 2) st'.1 st'.2 X α)) * nlPreAct st.2 X j α +
            st'.1 j * (y α - nlEval (powAct 2) st'.1 st'.2 X α) *
              (nlPreAct st.2 X j α - nlPreAct st'.2 X j α)) := by
      unfold nlHorizW; simp only [deriv_powAct2_eq, Finset.mul_sum]
      calc _ = -lam * (st.2 j k - st'.2 j k) +
            (∑ α, st.1 j * ((y α - nlEval (powAct 2) st.1 st.2 X α) * nlPreAct st.2 X j α * X k α) -
             ∑ α, st'.1 j * ((y α - nlEval (powAct 2) st'.1 st'.2 X α) * nlPreAct st'.2 X j α * X k α)) := by ring
        _ = _ := by
            rw [← Finset.sum_sub_distrib]; congr 1
            exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]
    have h2 : |∑ α : Fin N, X k α *
          ((st.1 j - st'.1 j) * (y α - nlEval (powAct 2) st.1 st.2 X α) * nlPreAct st.2 X j α +
            st'.1 j * ((y α - nlEval (powAct 2) st.1 st.2 X α) -
              (y α - nlEval (powAct 2) st'.1 st'.2 X α)) * nlPreAct st.2 X j α +
            st'.1 j * (y α - nlEval (powAct 2) st'.1 st'.2 X α) *
              (nlPreAct st.2 X j α - nlPreAct st'.2 X j α))| ≤
        (N : ℝ) * xs ^ 2 * (ubd * R + R * (ulip * R + ubd)) * δ := by
      calc _ ≤ ∑ α : Fin N, |X k α| *
              (|st.1 j - st'.1 j| * |y α - nlEval (powAct 2) st.1 st.2 X α| * |nlPreAct st.2 X j α| +
               |st'.1 j| * |(y α - nlEval (powAct 2) st.1 st.2 X α) -
                  (y α - nlEval (powAct 2) st'.1 st'.2 X α)| * |nlPreAct st.2 X j α| +
               |st'.1 j| * |y α - nlEval (powAct 2) st'.1 st'.2 X α| *
                  |nlPreAct st.2 X j α - nlPreAct st'.2 X j α|) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => by
              rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul, abs_mul]))
              exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_mul, abs_mul]))
        _ ≤ ∑ _α : Fin N, xs *
              (δ * ubd * (R * xs) + R * (ulip * δ) * (R * xs) + R * ubd * (δ * xs)) :=
            Finset.sum_le_sum fun α _ => mul_le_mul (abs_X_le_xSum X k α)
              (add_le_add
                (add_le_add
                  (mul_le_mul (mul_le_mul (hda j) (hu α) (abs_nonneg _) hδ)
                    (abs_preAct_le (X := X) hR hsn j α) (abs_nonneg _) (by positivity))
                  (mul_le_mul (mul_le_mul (ha' j) (hdu α) (abs_nonneg _) hR)
                    (abs_preAct_le (X := X) hR hsn j α) (abs_nonneg _) (by positivity)))
                (mul_le_mul (mul_le_mul (ha' j) (hu' α) (abs_nonneg _) hR)
                  (abs_preAct_sub_le j α) (abs_nonneg _) (by positivity)))
              (by positivity) hxs
        _ = (N : ℝ) * xs ^ 2 * (ubd * R + R * (ulip * R + ubd)) * δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hextra : 0 ≤ (N : ℝ) * (ulip * (R ^ 2 * xs ^ 2 / 2) + ubd * (R * xs ^ 2)) * δ := by positivity
    exact (abs_add_le _ _).trans (by
      show _ ≤ (|lam| + (N : ℝ) * (ulip * (R ^ 2 * xs ^ 2 / 2) + ubd * (R * xs ^ 2)) +
        (N : ℝ) * xs ^ 2 * (ubd * R + R * (ulip * R + ubd))) * δ
      linarith)

/-! ### 2. Unconditional A Priori Energy Dissipation, Balance Decay & Global Well-Posedness -/

private lemma quad_hasDerivAt_components {m d N : ℕ} {lam : ℝ}
    {X : Matrix (Fin d) (Fin N) ℝ} {y : Fin N → ℝ}
    {st : ℝ → QuadState m d} {t : ℝ}
    (hd : HasDerivAt st (quadField lam X y (st t)) t) :
    (∀ j : Fin m, HasDerivAt (fun s => (st s).1 j)
      (-lam * (st t).1 j + ∑ α : Fin N,
        (y α - nlEval (powAct 2) (st t).1 (st t).2 X α) *
          powAct 2 (nlPreAct (st t).2 X j α)) t) ∧
    (∀ j : Fin m, ∀ k : Fin d, HasDerivAt (fun s => (st s).2 j k)
      (-lam * (st t).2 j k + nlHorizW (powAct 2) (st t).1 (st t).2 X
        (fun α => y α - nlEval (powAct 2) (st t).1 (st t).2 X α) j k) t) :=
  ⟨fun j => hasDerivAt_pi.mp hd.fst j,
   fun j k => hasDerivAt_mat_apply hd.snd j k⟩

/-- Along any solution on `[0, T]`, `regMSE` is nonincreasing, `‖st t‖ ≤ √(2 E₀ / λ)`,
and every neuron obeys exact `1 : 2` exponential imbalance decay `e^{-2λt}`. -/
lemma quad_Icc_apriori {m d N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ)
    {st : ℝ → QuadState m d} {T : ℝ} (_hT : 0 ≤ T)
    (hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt st (quadField lam X y (st t)) (Icc 0 T) t) :
    let E₀ := regMSE (powAct 2) lam X y (st 0).1 (st 0).2
    (∀ t ∈ Icc (0 : ℝ) T, regMSE (powAct 2) lam X y (st t).1 (st t).2 ≤ E₀) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ‖st t‖ ≤ Real.sqrt (2 * E₀ / lam)) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin m,
      degImb 2 (st t).1 (st t).2 j =
        Real.exp (-2 * lam * t) * degImb 2 (st 0).1 (st 0).2 j) := by
  intro E₀
  have hcont_st : ContinuousOn st (Icc 0 T) := fun t ht => (hd t ht).continuousWithinAt
  have hcont_a : ∀ j, ContinuousOn (fun s => (st s).1 j) (Icc 0 T) :=
    fun j => (continuous_apply j).continuousOn.comp (continuous_fst.continuousOn.comp hcont_st (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hcont_W : ∀ j k, ContinuousOn (fun s => (st s).2 j k) (Icc 0 T) :=
    fun j k => (continuous_apply k).continuousOn.comp
      ((continuous_apply j).continuousOn.comp (continuous_snd.continuousOn.comp hcont_st (mapsTo_univ _ _)) (mapsTo_univ _ _))
      (mapsTo_univ _ _)
  have hcont_pre : ∀ j α, ContinuousOn (fun s => nlPreAct (st s).2 X j α) (Icc 0 T) := fun j α => by
    unfold nlPreAct; change ContinuousOn (fun s => ∑ k : Fin d, (st s).2 j k * X k α) (Icc 0 T)
    exact continuousOn_finset_sum _ fun k _ => (hcont_W j k).mul continuousOn_const
  have hcont_eval : ∀ α, ContinuousOn (fun s => nlEval (powAct 2) (st s).1 (st s).2 X α) (Icc 0 T) :=
    fun α => continuousOn_finset_sum _ fun j _ =>
      (hcont_a j).mul (by
        have : (fun s => powAct 2 (nlPreAct (st s).2 X j α)) =
            fun s => (nlPreAct (st s).2 X j α) ^ 2 / 2 := funext fun _ => powAct2_eq _
        rw [this]; exact ((hcont_pre j α).pow 2).div_const 2)
  have hcont_E : ContinuousOn (fun s => regMSE (powAct 2) lam X y (st s).1 (st s).2) (Icc 0 T) := by
    have hfun : (fun s => regMSE (powAct 2) lam X y (st s).1 (st s).2) =
        fun s => (1 / 2 : ℝ) * (∑ α : Fin N, (nlEval (powAct 2) (st s).1 (st s).2 X α - y α) ^ 2) +
          (lam / 2) * ((∑ j : Fin m, (st s).1 j ^ 2) + ∑ j : Fin m, ∑ k : Fin d, (st s).2 j k ^ 2) :=
      funext fun s => by unfold regMSE; rw [frobNorm_sq_eq_sum]
    rw [hfun]
    exact (continuousOn_const.mul (continuousOn_finset_sum _ fun α _ =>
      ((hcont_eval α).sub continuousOn_const).pow 2)).add
      (continuousOn_const.mul ((continuousOn_finset_sum _ fun j _ => (hcont_a j).pow 2).add
        (continuousOn_finset_sum _ fun j _ => continuousOn_finset_sum _ fun k _ => (hcont_W j k).pow 2)))
  have hE_d : ∀ t ∈ Ioo (0 : ℝ) T, ∃ dv : ℝ,
      HasDerivAt (fun s => regMSE (powAct 2) lam X y (st s).1 (st s).2) dv t ∧ dv ≤ 0 := by
    intro t ht
    have hda := quad_hasDerivAt_components ((hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    have hdE : HasDerivAt (fun s => regMSE (powAct 2) lam X y (st s).1 (st s).2)
        (-(∑ j : Fin m, (quadField lam X y (st t)).1 j ^ 2) -
          ∑ j : Fin m, ∑ k : Fin d, (quadField lam X y (st t)).2 j k ^ 2) t := by
      have hfun : (fun s => regMSE (powAct 2) lam X y (st s).1 (st s).2) =
          fun s => (1 / 2 : ℝ) * (∑ α : Fin N, (nlEval (powAct 2) (st s).1 (st s).2 X α - y α) ^ 2) +
            (lam / 2) * ((∑ j : Fin m, (st s).1 j ^ 2) + ∑ j : Fin m, ∑ k : Fin d, (st s).2 j k ^ 2) :=
        funext fun s => by unfold regMSE; rw [frobNorm_sq_eq_sum]
      rw [hfun]
      set adot : Fin m → ℝ := (quadField lam X y (st t)).1
      set Wdot : Matrix (Fin m) (Fin d) ℝ := (quadField lam X y (st t)).2
      set u : Fin N → ℝ := fun α => y α - nlEval (powAct 2) (st t).1 (st t).2 X α
      have hda1 : ∀ j, HasDerivAt (fun s => (st s).1 j) (adot j) t := hda.1
      have hda2 : ∀ j k, HasDerivAt (fun s => (st s).2 j k) (Wdot j k) t := hda.2
      have hf : ∀ α : Fin N, HasDerivAt (fun s => nlEval (powAct 2) (st s).1 (st s).2 X α)
          (∑ j : Fin m, (adot j * (nlPreAct (st t).2 X j α ^ 2 / 2) +
            (st t).1 j * nlPreAct (st t).2 X j α * ∑ k : Fin d, Wdot j k * X k α)) t := fun α => by
        have hfeq : (fun s => nlEval (powAct 2) (st s).1 (st s).2 X α) =
            fun s => ∑ j : Fin m, (st s).1 j * (nlPreAct (st s).2 X j α ^ 2 / 2) :=
          funext fun s => by unfold nlEval; exact Finset.sum_congr rfl fun j _ => by rw [powAct2_eq]
        rw [hfeq]
        refine HasDerivAt.fun_sum fun j _ => ?_
        have hz : HasDerivAt (fun s => nlPreAct (st s).2 X j α) (∑ k : Fin d, Wdot j k * X k α) t := by
          unfold nlPreAct; change HasDerivAt (fun s => ∑ k : Fin d, (st s).2 j k * X k α) _ t
          exact HasDerivAt.fun_sum fun k _ => (hda2 j k).mul_const (X k α)
        have hz2 : HasDerivAt (fun s => nlPreAct (st s).2 X j α ^ 2 / 2)
            (nlPreAct (st t).2 X j α * ∑ k : Fin d, Wdot j k * X k α) t :=
          ((hz.pow 2).div_const 2).congr_deriv (by ring)
        exact ((hda1 j).mul hz2).congr_deriv (by ring)
      have hmse := ((HasDerivAt.fun_sum fun α (_ : α ∈ Finset.univ) =>
        ((hf α).sub_const (y α)).pow 2).const_mul (1 / 2 : ℝ))
      have hreg := ((HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (hda1 j).pow 2).add
        (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
          HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (hda2 j k).pow 2)).const_mul (lam / 2)
      refine (hmse.add hreg).congr_deriv ?_
      have hA : ∑ j : Fin m, adot j * (∑ α : Fin N, u α * (nlPreAct (st t).2 X j α ^ 2 / 2)) =
          ∑ α : Fin N, u α * ∑ j : Fin m, adot j * (nlPreAct (st t).2 X j α ^ 2 / 2) := by
        calc _ = ∑ j, ∑ α, adot j * (u α * (nlPreAct (st t).2 X j α ^ 2 / 2)) :=
              Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
          _ = ∑ α, ∑ j, adot j * (u α * (nlPreAct (st t).2 X j α ^ 2 / 2)) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hW : ∑ j : Fin m, ∑ k : Fin d,
            Wdot j k * ((st t).1 j * ∑ α : Fin N, u α * nlPreAct (st t).2 X j α * X k α) =
          ∑ α : Fin N, u α * ∑ j : Fin m,
            (st t).1 j * nlPreAct (st t).2 X j α * ∑ k : Fin d, Wdot j k * X k α := by
        calc _ = ∑ j, ∑ k, ∑ α,
                Wdot j k * ((st t).1 j * (u α * nlPreAct (st t).2 X j α * X k α)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                rw [Finset.mul_sum, Finset.mul_sum]
          _ = ∑ j, ∑ α, ∑ k,
                Wdot j k * ((st t).1 j * (u α * nlPreAct (st t).2 X j α * X k α)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ α, ∑ j, ∑ k,
                Wdot j k * ((st t).1 j * (u α * nlPreAct (st t).2 X j α * X k α)) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun α _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
      have hadot_sq : ∑ j : Fin m, adot j ^ 2 =
          -lam * (∑ j : Fin m, adot j * (st t).1 j) +
            ∑ j : Fin m, adot j * ∑ α : Fin N, u α * (nlPreAct (st t).2 X j α ^ 2 / 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : adot j = -lam * (st t).1 j + ∑ α : Fin N, u α * (nlPreAct (st t).2 X j α ^ 2 / 2) := by
          dsimp only [adot, u]; change -lam * (st t).1 j + ∑ α, _ = _
          simp only [powAct2_eq]
        rw [sq]; nth_rw 2 [hj]; ring
      have hWdot_sq : ∑ j : Fin m, ∑ k : Fin d, Wdot j k ^ 2 =
          -lam * (∑ j : Fin m, ∑ k : Fin d, Wdot j k * (st t).2 j k) +
            ∑ j : Fin m, ∑ k : Fin d,
              Wdot j k * ((st t).1 j * ∑ α : Fin N, u α * nlPreAct (st t).2 X j α * X k α) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hjk : Wdot j k = -lam * (st t).2 j k +
            (st t).1 j * ∑ α : Fin N, u α * nlPreAct (st t).2 X j α * X k α := by
          dsimp only [Wdot, u]; change -lam * (st t).2 j k + nlHorizW _ _ _ _ _ j k = _
          unfold nlHorizW; simp only [deriv_powAct2_eq]
        rw [sq]; nth_rw 2 [hjk]; ring
      have hmse_eq : (1 / 2 : ℝ) * ∑ α : Fin N,
            2 * (nlEval (powAct 2) (st t).1 (st t).2 X α - y α) *
              (∑ j : Fin m, (adot j * (nlPreAct (st t).2 X j α ^ 2 / 2) +
                (st t).1 j * nlPreAct (st t).2 X j α * ∑ k : Fin d, Wdot j k * X k α)) =
          -(∑ α : Fin N, u α * ∑ j : Fin m, adot j * (nlPreAct (st t).2 X j α ^ 2 / 2)) -
            ∑ α : Fin N, u α * ∑ j : Fin m,
              (st t).1 j * nlPreAct (st t).2 X j α * ∑ k : Fin d, Wdot j k * X k α := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_add_distrib]; dsimp only [u]; ring
      have hreg_eq : lam / 2 * (∑ j : Fin m, 2 * (st t).1 j * adot j +
            ∑ j : Fin m, ∑ k : Fin d, 2 * (st t).2 j k * Wdot j k) =
          lam * (∑ j : Fin m, adot j * (st t).1 j) +
            lam * (∑ j : Fin m, ∑ k : Fin d, Wdot j k * (st t).2 j k) := by
        have h1 : ∑ j : Fin m, 2 * (st t).1 j * adot j = 2 * ∑ j : Fin m, adot j * (st t).1 j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        have h2 : ∑ j : Fin m, ∑ k : Fin d, 2 * (st t).2 j k * Wdot j k =
            2 * ∑ j : Fin m, ∑ k : Fin d, Wdot j k * (st t).2 j k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, h2]; ring
      simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
      rw [hmse_eq, hreg_eq, hadot_sq, hWdot_sq, hA, hW]
      ring
    exact ⟨_, hdE, sub_nonpos.mpr (le_trans
      (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
  have hE_le : ∀ t ∈ Icc (0 : ℝ) T, regMSE (powAct 2) lam X y (st t).1 (st t).2 ≤ E₀ := fun t ht =>
    le_of_hasDerivAt_nonpos_except_finset ∅ ht.1 (hcont_E.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs _ => hE_d s ⟨hs.1, hs.2.trans_le ht.2⟩)
  have hnorm_le : ∀ t ∈ Icc (0 : ℝ) T, ‖st t‖ ≤ Real.sqrt (2 * E₀ / lam) :=
    fun t ht => norm_state_le_of_regMSE hlam X y (st t) (hE_le t ht)
  have himb : ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin m,
      degImb 2 (st t).1 (st t).2 j =
        Real.exp (-2 * lam * t) * degImb 2 (st 0).1 (st 0).2 j := fun t ht j => by
    have hcont_i : ContinuousOn (fun s => degImb 2 (st s).1 (st s).2 j) (Icc 0 t) := by
      unfold degImb
      exact ((continuousOn_finset_sum _ fun k _ => (hcont_W j k).pow 2).sub
        (continuousOn_const.mul ((hcont_a j).pow 2))).mono (Icc_subset_Icc le_rfl ht.2)
    have hdec := exp_decay_Icc_of_hasDerivAt_except_finset (c := 2 * lam) ∅ ht.1 hcont_i
      fun s hs _ => by
        have hda := quad_hasDerivAt_components
          ((hd s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩).hasDerivAt
            (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
        have hi := powAct_neuron_balance_wd_hasDerivAt (by decide : 1 ≤ 2) lam X
          (u := fun α => y α - nlEval (powAct 2) (st s).1 (st s).2 X α) j
          ((hda.1 j).congr_deriv (by ring))
          (fun k => (hda.2 j k).congr_deriv (by ring))
        exact hi.congr_deriv (by ring)
    simpa [sub_zero, neg_mul] using hdec
  exact ⟨hE_le, hnorm_le, himb⟩

private structure QuadSolPrefix (m d N : ℕ) (lam : ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (y : Fin N → ℝ) (st₀ : QuadState m d) (B Δ : ℝ) (n : ℕ) where
  fn : ℝ → QuadState m d
  h0 : fn 0 = st₀
  hderiv : ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) * Δ), HasDerivWithinAt fn (quadField lam X y (fn t)) (Icc 0 ((n : ℝ) * Δ)) t
  hbd : ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) * Δ), ‖fn t‖ ≤ B

/-- **Unconditional Global Forward-Time Picard–Lindelöf Existence & Uniqueness**:
For ALL `m, d, N : ℕ`, ALL `λ > 0`, ALL `X, y`, and ALL initializations `(a₀, W₀)`,
there exists a UNIQUE global trajectory on `[0, ∞)` with nonincreasing `regMSE`,
uniform coercive bound `‖st t‖ ≤ √(2 E₀ / λ)`, and unconditional exact `e^{-2λt}` decay of
every neuron's `1 : 2` imbalance `degImb 2`. -/
theorem quad_regMSE_gf_exists_unique_forward {m d N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ) (st₀ : QuadState m d) :
    let E₀ := regMSE (powAct 2) lam X y st₀.1 st₀.2
    ∃ st : ℝ → QuadState m d,
      st 0 = st₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt st (quadField lam X y (st t)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt st (quadField lam X y (st t)) t) ∧
      (∀ t ≥ 0, regMSE (powAct 2) lam X y (st t).1 (st t).2 ≤ E₀) ∧
      (∀ t ≥ 0, ‖st t‖ ≤ Real.sqrt (2 * E₀ / lam)) ∧
      (∀ t ≥ 0, ∀ j : Fin m,
        degImb 2 (st t).1 (st t).2 j =
          Real.exp (-2 * lam * t) * degImb 2 st₀.1 st₀.2 j) ∧
      (∀ u : ℝ → QuadState m d, u 0 = st₀ →
        (∀ t ≥ 0, HasDerivWithinAt u (quadField lam X y (u t)) (Ici 0) t) →
        ∀ t ≥ 0, u t = st t) := by
  intro E₀
  set B : ℝ := Real.sqrt (2 * E₀ / lam)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  set R : ℝ := B + 1
  have hR_nn : 0 ≤ R := by linarith
  set L : ℝ := quadFieldBd m N lam (xSum X) (ySum y) R
  have hL_nn : 0 ≤ L := by
    dsimp only [L]; unfold quadFieldBd; dsimp only; have := xSum_nonneg X; have := ySum_nonneg y; positivity
  set Δ : ℝ := 1 / (L + 1)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hLΔ_le1 : L * Δ ≤ 1 := by
    dsimp only [Δ]; rw [mul_one_div, div_le_one (by linarith)]; linarith
  have hbd_step : ∀ x : QuadState m d, ‖x‖ ≤ B →
      ∀ t₀ : ℝ, ∃ α : ℝ → QuadState m d, α t₀ = x ∧
        ∀ t ∈ Icc t₀ (t₀ + Δ), HasDerivWithinAt α (quadField lam X y (α t)) (Icc t₀ (t₀ + Δ)) t := by
    intro x hx t₀
    have hsub : Metric.closedBall x (1 : ℝ≥0) ⊆ Metric.closedBall (0 : QuadState m d) R := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖z‖ = ‖(z - x) + x‖ := by abel_nf
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ 1 + B := add_le_add (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz) hx
        _ = R := by dsimp only [R]; ring
    have hpl : IsPicardLindelof (fun _ => quadField lam X y)
        (tmin := t₀) (tmax := t₀ + Δ) ⟨t₀, le_rfl, by linarith⟩
        x 1 0 ⟨L, hL_nn⟩
        ⟨quadFieldLip m N lam (xSum X) (ySum y) R,
          by unfold quadFieldLip; dsimp only; have := xSum_nonneg X; have := ySum_nonneg y; positivity⟩ :=
      IsPicardLindelof.of_time_independent
        (fun z hz => quadField_norm_le_closedBall lam X y hR_nn (hsub hz))
        ((quadField_lipschitzOnWith_closedBall lam X y hR_nn).mono hsub)
        (by
          simp only [NNReal.coe_mk, NNReal.coe_one, NNReal.coe_zero, sub_zero,
            add_sub_cancel_left, sub_self, max_eq_left hΔ_pos.le]
          exact hLΔ_le1)
    exact IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ hpl
  let stepFn : ∀ (n : ℕ) (prev : QuadSolPrefix m d N lam X y st₀ B Δ n),
      {s : QuadSolPrefix m d N lam X y st₀ B Δ (n + 1) // ∀ t ≤ (n : ℝ) * Δ, s.fn t = prev.fn t} :=
    fun n prev => by
      let t₀ : ℝ := (n : ℝ) * Δ
      let t₁ : ℝ := ((n + 1 : ℕ) : ℝ) * Δ
      have ht₀_nn : 0 ≤ t₀ := by dsimp only [t₀]; positivity
      have ht₁_eq : t₁ = t₀ + Δ := by dsimp only [t₀, t₁]; push_cast; ring
      have hex := hbd_step (prev.fn t₀) (prev.hbd t₀ (right_mem_Icc.mpr ht₀_nn)) t₀
      let α : ℝ → QuadState m d := Classical.choose hex
      have hα_spec := Classical.choose_spec hex
      let h : ℝ → QuadState m d := fun t => if t ≤ t₀ then prev.fn t else α t
      have hh_deriv : ∀ t ∈ Icc (0 : ℝ) t₁,
          HasDerivWithinAt h (quadField lam X y (h t)) (Icc 0 t₁) t := by
        have hg := hasDerivWithinAt_glue_Icc (a := 0) (b := t₀) (c := t₁)
          (f' := fun t => quadField lam X y (prev.fn t))
          (g' := fun t => quadField lam X y (α t))
          ht₀_nn (by linarith) hα_spec.1.symm (by dsimp only [α]; rw [hα_spec.1])
          prev.hderiv (by simpa only [ht₁_eq] using hα_spec.2)
        intro t ht
        refine (hg t ht).congr_deriv ?_
        by_cases hle : t ≤ t₀ <;> simp [h, hle]
      have hh0 : h 0 = st₀ := by dsimp only [h]; rw [if_pos ht₀_nn]; exact prev.h0
      have hap := quad_Icc_apriori hlam X y (by dsimp only [t₁]; positivity) hh_deriv
      have hh_bd : ∀ t ∈ Icc (0 : ℝ) t₁, ‖h t‖ ≤ B := fun t ht => by
        simpa [hh0, E₀, B] using hap.2.1 t ht
      exact ⟨⟨h, hh0, hh_deriv, hh_bd⟩, fun t ht => by dsimp only [h]; exact if_pos ht⟩
  let base : QuadSolPrefix m d N lam X y st₀ B Δ 0 :=
    ⟨fun _ => st₀, rfl,
      fun t ht => by
        have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
        subst ht0
        have : Icc (0 : ℝ) ((0 : ℕ) * Δ) = {0} := by simp
        rw [this, hasDerivWithinAt_iff_tendsto_slope]; simp,
      fun _ _ => norm_state_le_of_regMSE hlam X y st₀ le_rfl⟩
  let seq : ∀ n : ℕ, QuadSolPrefix m d N lam X y st₀ B Δ n :=
    Nat.rec base (fun n prev => (stepFn n prev).val)
  have hseq_agree : ∀ {k n : ℕ}, k ≤ n → ∀ t ≤ (k : ℝ) * Δ, (seq n).fn t = (seq k).fn t := by
    intro k n hkn; induction hkn with
    | refl => intro _ _; rfl
    | @step j hkj ih =>
      intro t ht
      have htj : t ≤ (j : ℝ) * Δ := le_trans ht (mul_le_mul_of_nonneg_right (by exact_mod_cast hkj) hΔ_pos.le)
      rw [(stepFn j (seq j)).property t htj, ih t ht]
  let st : ℝ → QuadState m d := fun t => if t ≤ 0 then st₀ else (seq ⌈t / Δ⌉₊).fn t
  have hst_eq_seq : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) * Δ), st t = (seq n).fn t := by
    intro n t ht
    by_cases ht0 : t ≤ 0
    · have : t = 0 := le_antisymm ht0 ht.1; subst this; simp [st, (seq n).h0]
    · simp only [st, ht0, ↓reduceIte]
      have hm_le_n : ⌈t / Δ⌉₊ ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ hΔ_pos).mpr ht.2)
      have ht_le_m : t ≤ (⌈t / Δ⌉₊ : ℝ) * Δ := (div_le_iff₀ hΔ_pos).mp (Nat.le_ceil (t / Δ))
      exact (hseq_agree hm_le_n t ht_le_m).symm
  have hst0 : st 0 = st₀ := by simp [st]
  have hst_deriv_Ici : ∀ t ≥ 0, HasDerivWithinAt st (quadField lam X y (st t)) (Ici 0) t := by
    intro t ht
    set n : ℕ := ⌈t / Δ⌉₊ + 1
    have ht_lt : t < (n : ℝ) * Δ :=
      (div_lt_iff₀ hΔ_pos).mp (by dsimp only [n]; push_cast; linarith [Nat.le_ceil (t / Δ)])
    have hmem : t ∈ Icc (0 : ℝ) ((n : ℝ) * Δ) := ⟨ht, ht_lt.le⟩
    have hd_Ici : HasDerivWithinAt (seq n).fn (quadField lam X y ((seq n).fn t)) (Ici 0) t :=
      ((seq n).hderiv t hmem).mono_of_mem_nhdsWithin (by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht_lt), self_mem_nhdsWithin] with x hx hxi
        exact ⟨hxi, hx.le⟩)
    rw [hst_eq_seq n t hmem]
    refine hd_Ici.congr_of_eventuallyEq ?_ (hst_eq_seq n t hmem)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht_lt), self_mem_nhdsWithin] with x hx hxi
    exact hst_eq_seq n x ⟨hxi, hx.le⟩
  have hst_deriv_pos : ∀ t > 0, HasDerivAt st (quadField lam X y (st t)) t :=
    fun t ht => (hst_deriv_Ici t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hst_ap : ∀ T ≥ 0,
      (∀ t ∈ Icc (0 : ℝ) T, regMSE (powAct 2) lam X y (st t).1 (st t).2 ≤ E₀) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ‖st t‖ ≤ B) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin m,
        degImb 2 (st t).1 (st t).2 j = Real.exp (-2 * lam * t) * degImb 2 st₀.1 st₀.2 j) :=
    fun T hT => by
      have hap := quad_Icc_apriori hlam X y hT fun t ht => (hst_deriv_Ici t ht.1).mono Icc_subset_Ici_self
      simpa only [hst0] using hap
  have hst_unique : ∀ u : ℝ → QuadState m d, u 0 = st₀ →
      (∀ t ≥ 0, HasDerivWithinAt u (quadField lam X y (u t)) (Ici 0) t) →
      ∀ t ≥ 0, u t = st t := by
    intro u hu0 hu_d t ht
    set T : ℝ := t + 1
    have hT_pos : 0 < T := by linarith
    have hu_cont : ContinuousOn u (Icc 0 T) := fun s hs => ((hu_d s hs.1).mono Icc_subset_Ici_self).continuousWithinAt
    have hst_cont : ContinuousOn st (Icc 0 T) := fun s hs => ((hst_deriv_Ici s hs.1).mono Icc_subset_Ici_self).continuousWithinAt
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT_pos.le) hu_cont.norm
    set Rbig : ℝ := max R ‖u s₀‖
    have hRbig_nn : 0 ≤ Rbig := le_trans hR_nn (le_max_left _ _)
    have hlip := quadField_lipschitzOnWith_closedBall (m := m) lam X y hRbig_nn
    have heq := ODE_solution_unique_of_mem_Icc_right (a := 0) (b := T)
      (v := fun _ => quadField lam X y)
      (s := fun _ => Metric.closedBall 0 Rbig)
      (K := ⟨quadFieldLip m N lam (xSum X) (ySum y) Rbig,
        by unfold quadFieldLip; dsimp only; have := xSum_nonneg X; have := ySum_nonneg y; positivity⟩)
      (fun _ _ => hlip) hu_cont
      (fun s hs => (hu_d s hs.1).mono (Ici_subset_Ici.mpr hs.1))
      (fun s hs => by rw [Metric.mem_closedBall, dist_zero_right]; exact (hs₀ ⟨hs.1, hs.2.le⟩).trans (le_max_right _ _))
      hst_cont
      (fun s hs => (hst_deriv_Ici s hs.1).mono (Ici_subset_Ici.mpr hs.1))
      (fun s hs => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact ((hst_ap T hT_pos.le).2.1 s ⟨hs.1, hs.2.le⟩).trans ((by dsimp [R]; linarith : B ≤ R).trans (le_max_left _ _)))
      (hu0.trans hst0.symm)
    exact heq ⟨ht, by linarith⟩
  exact ⟨st, hst0, hst_deriv_Ici, hst_deriv_pos,
    fun t ht => (hst_ap t ht).1 t ⟨ht, le_rfl⟩,
    fun t ht => (hst_ap t ht).2.1 t ⟨ht, le_rfl⟩,
    fun t ht j => (hst_ap t ht).2.2 t ⟨ht, le_rfl⟩ j,
    hst_unique⟩

/-! ### 3. Exact Row-Gram Coupling ODE & `O(d)` Equivariance -/

/-- Exact row-Gram orthogonality-coupling ODE for the quadratic net:
`d/dt (W Wᵀ)_{j₁ j₂} = (a_{j₁} + a_{j₂})(w_{j₁}ᵀ U w_{j₂}) - 2 λ (W Wᵀ)_{j₁ j₂}`! -/
theorem quad_gram_hasDerivAt {m d N : ℕ} {lam : ℝ}
    {X : Matrix (Fin d) (Fin N) ℝ} {y : Fin N → ℝ}
    {st : ℝ → QuadState m d} {t : ℝ}
    (hd : HasDerivAt st (quadField lam X y (st t)) t) (j₁ j₂ : Fin m) :
    HasDerivAt (fun s => ((st s).2 * ((st s).2)ᵀ) j₁ j₂)
      (((st t).1 j₁ + (st t).1 j₂) *
          ((st t).2 * quadResMat X y (st t).1 (st t).2 * ((st t).2)ᵀ) j₁ j₂ -
        2 * lam * ((st t).2 * ((st t).2)ᵀ) j₁ j₂) t := by
  have hW := (quad_hasDerivAt_components hd).2
  have hsum : HasDerivAt (fun s => ∑ k : Fin d, (st s).2 j₁ k * (st s).2 j₂ k)
      (∑ k : Fin d, ((quadField lam X y (st t)).2 j₁ k * (st t).2 j₂ k +
        (st t).2 j₁ k * (quadField lam X y (st t)).2 j₂ k)) t :=
    HasDerivAt.fun_sum fun k _ => (hW j₁ k).mul (hW j₂ k)
  have hfun : (fun s => ((st s).2 * ((st s).2)ᵀ) j₁ j₂) =
      fun s => ∑ k : Fin d, (st s).2 j₁ k * (st s).2 j₂ k :=
    funext fun _ => by simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hfun]; refine hsum.congr_deriv ?_
  have hU_sym : (quadResMat X y (st t).1 (st t).2)ᵀ = quadResMat X y (st t).1 (st t).2 := by
    ext k₁ k₂; unfold quadResMat; simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hterm : ∀ j j' : Fin m,
      ∑ k : Fin d, (quadField lam X y (st t)).2 j k * (st t).2 j' k =
        (st t).1 j * ((st t).2 * quadResMat X y (st t).1 (st t).2 * ((st t).2)ᵀ) j j' -
          lam * ((st t).2 * ((st t).2)ᵀ) j j' := fun j j' => by
    have hmul : ∑ k : Fin d, (quadField lam X y (st t)).2 j k * (st t).2 j' k =
        ((quadField lam X y (st t)).2 * ((st t).2)ᵀ) j j' := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hmul, quadField_snd_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.diagonal_mul]
    simp only [Matrix.mul_assoc]
  have hsym_mid : ((st t).2 * quadResMat X y (st t).1 (st t).2 * ((st t).2)ᵀ) j₂ j₁ =
      ((st t).2 * quadResMat X y (st t).1 (st t).2 * ((st t).2)ᵀ) j₁ j₂ := by
    have := congr_fun (congr_fun (show ((st t).2 * quadResMat X y (st t).1 (st t).2 * ((st t).2)ᵀ)ᵀ =
        (st t).2 * quadResMat X y (st t).1 (st t).2 * ((st t).2)ᵀ by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hU_sym, Matrix.mul_assoc]) j₁) j₂
    simpa [Matrix.transpose_apply] using this
  have hsym_G : ((st t).2 * ((st t).2)ᵀ) j₂ j₁ = ((st t).2 * ((st t).2)ᵀ) j₁ j₂ := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  rw [Finset.sum_add_distrib, hterm j₁ j₂,
    show ∑ k : Fin d, (st t).2 j₁ k * (quadField lam X y (st t)).2 j₂ k =
      ∑ k : Fin d, (quadField lam X y (st t)).2 j₂ k * (st t).2 j₁ k from
        Finset.sum_congr rfl fun _ _ => mul_comm _ _,
    hterm j₂ j₁, hsym_mid, hsym_G]
  ring

/-- Orthogonal matrix predicate `Q ∈ O(d)`. -/
def IsOrthMat {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Qᵀ * Q = 1 ∧ Q * Qᵀ = 1

/-- Exact `O(d)` equivariance of `quadField` under `(X, W) ↦ (Qᵀ X, W Q)`. -/
lemma quadField_orth_equivariant {m d N : ℕ} (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : IsOrthMat Q) (st : QuadState m d) :
    quadField lam (Qᵀ * X) y (st.1, st.2 * Q) =
      ((quadField lam X y st).1, (quadField lam X y st).2 * Q) := by
  have hpre : st.2 * Q * (Qᵀ * X) = st.2 * X := by
    calc st.2 * Q * (Qᵀ * X) = st.2 * (Q * Qᵀ) * X := by simp only [Matrix.mul_assoc]
      _ = st.2 * X := by rw [hQ.2, Matrix.mul_one]
  have heval : ∀ α, nlEval (powAct 2) st.1 (st.2 * Q) (Qᵀ * X) α = nlEval (powAct 2) st.1 st.2 X α :=
    fun α => by unfold nlEval nlPreAct; rw [hpre]
  have hU : quadResMat (Qᵀ * X) y st.1 (st.2 * Q) = Qᵀ * quadResMat X y st.1 st.2 * Q := by
    ext k₁ k₂; unfold quadResMat; simp only [Matrix.of_apply, heval]
    calc ∑ α : Fin N, (y α - nlEval (powAct 2) st.1 st.2 X α) * (Qᵀ * X) k₁ α * (Qᵀ * X) k₂ α
        = ∑ α : Fin N, ∑ r₁ : Fin d, ∑ r₂ : Fin d,
            Qᵀ k₁ r₁ * ((y α - nlEval (powAct 2) st.1 st.2 X α) * X r₁ α * X r₂ α) * Q r₂ k₂ := by
          refine Finset.sum_congr rfl fun α _ => ?_
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          calc (y α - nlEval (powAct 2) st.1 st.2 X α) * (∑ r₁ : Fin d, Q r₁ k₁ * X r₁ α) *
                (∑ r₂ : Fin d, Q r₂ k₂ * X r₂ α)
              = (∑ r₁ : Fin d, (y α - nlEval (powAct 2) st.1 st.2 X α) * (Q r₁ k₁ * X r₁ α)) *
                (∑ r₂ : Fin d, Q r₂ k₂ * X r₂ α) := by congr 1; exact Finset.mul_sum ..
            _ = ∑ r₁ : Fin d, ((y α - nlEval (powAct 2) st.1 st.2 X α) * (Q r₁ k₁ * X r₁ α)) *
                (∑ r₂ : Fin d, Q r₂ k₂ * X r₂ α) := Finset.sum_mul ..
            _ = ∑ r₁ : Fin d, ∑ r₂ : Fin d,
                Q r₁ k₁ * ((y α - nlEval (powAct 2) st.1 st.2 X α) * X r₁ α * X r₂ α) * Q r₂ k₂ :=
              Finset.sum_congr rfl fun r₁ _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r₂ _ => by ring
      _ = ∑ r₂ : Fin d, (∑ r₁ : Fin d, Qᵀ k₁ r₁ *
            ∑ α : Fin N, (y α - nlEval (powAct 2) st.1 st.2 X α) * X r₁ α * X r₂ α) * Q r₂ k₂ := by
          trans ∑ r₁ : Fin d, ∑ α : Fin N, ∑ r₂ : Fin d,
              Qᵀ k₁ r₁ * ((y α - nlEval (powAct 2) st.1 st.2 X α) * X r₁ α * X r₂ α) * Q r₂ k₂
          · exact Finset.sum_comm
          · trans ∑ r₁ : Fin d, ∑ r₂ : Fin d, ∑ α : Fin N,
                Qᵀ k₁ r₁ * ((y α - nlEval (powAct 2) st.1 st.2 X α) * X r₁ α * X r₂ α) * Q r₂ k₂
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r₂ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r₁ _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
      _ = (Qᵀ * Matrix.of (fun r₁ r₂ =>
            ∑ α : Fin N, (y α - nlEval (powAct 2) st.1 st.2 X α) * X r₁ α * X r₂ α) * Q) k₁ k₂ := by
          simp only [Matrix.mul_apply, Matrix.of_apply]
  apply Prod.ext
  · funext j; change -lam * st.1 j + ∑ α, _ = -lam * st.1 j + ∑ α, _
    congr 1; exact Finset.sum_congr rfl fun α _ => by
      dsimp only; rw [heval α]; unfold nlPreAct; rw [hpre]
  · rw [quadField_snd_eq, quadField_snd_eq, hU]
    calc Matrix.diagonal st.1 * (st.2 * Q) * (Qᵀ * quadResMat X y st.1 st.2 * Q) - lam • (st.2 * Q)
        = Matrix.diagonal st.1 * st.2 * (Q * Qᵀ) * quadResMat X y st.1 st.2 * Q - (lam • st.2) * Q := by
          simp only [Matrix.mul_assoc, Matrix.smul_mul]
      _ = (Matrix.diagonal st.1 * st.2 * quadResMat X y st.1 st.2 - lam • st.2) * Q := by
          rw [hQ.2, Matrix.mul_one, Matrix.sub_mul]

/-- Frobenius norm is invariant under `A ↦ Qᵀ A Q` for any `Q ∈ O(d)`. -/
lemma frobNorm_orth_conj {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : IsOrthMat Q)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (Qᵀ * A * Q) = frobNorm A := by
  have htr : ∀ M : Matrix (Fin d) (Fin d) ℝ, frobNorm M ^ 2 = Matrix.trace (Mᵀ * M) := fun M => by
    rw [frobNorm_sq_eq_sum, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  have hsq : frobNorm (Qᵀ * A * Q) ^ 2 = frobNorm A ^ 2 := by
    rw [htr, htr]
    have h1 : (Qᵀ * A * Q)ᵀ * (Qᵀ * A * Q) = Qᵀ * (Aᵀ * A) * Q := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [show Q * (Qᵀ * (A * Q)) = (Q * Qᵀ) * (A * Q) by simp only [Matrix.mul_assoc], hQ.2,
        Matrix.one_mul]
    rw [h1, Matrix.trace_mul_cycle, hQ.2, Matrix.one_mul]
  have hs := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (frobNorm_nonneg _)] at hs

/-! ### 4. Unconditional `O(d)`-Frame-Aligned `e^{-2λt}` NFA Decay (Discharging `M53`) -/

/-- Each data column of `Qᵀ X` is supported on at most one coordinate axis. -/
def IsFrameAligned {d N : ℕ} (X : Matrix (Fin d) (Fin N) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsOrthMat Q ∧ ∀ α : Fin N, ∃ k₀ : Fin d, ∀ k : Fin d, k ≠ k₀ → (Qᵀ * X) k α = 0

/-- Rows of `W Q` lie along distinct coordinate axes `ι j`. -/
def IsRowFrameAligned {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (ι : Fin m → Fin d) : Prop :=
  Function.Injective ι ∧ ∀ j : Fin m, ∀ k : Fin d, k ≠ ι j → (W * Q) j k = 0

private lemma quadResMat_diag_of_axisAligned {m d N : ℕ}
    {X : Matrix (Fin d) (Fin N) ℝ} (hX : ∀ α : Fin N, ∃ k₀ : Fin d, ∀ k : Fin d, k ≠ k₀ → X k α = 0)
    (y : Fin N → ℝ) (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    {k₁ k₂ : Fin d} (hne : k₁ ≠ k₂) :
    quadResMat X y a W k₁ k₂ = 0 := by
  unfold quadResMat; simp only [Matrix.of_apply]
  refine Finset.sum_eq_zero fun α _ => ?_
  obtain ⟨k₀, hk₀⟩ := hX α
  by_cases h1 : k₁ = k₀
  · rw [hk₀ k₂ (by rw [← h1]; exact hne.symm)]; ring
  · rw [hk₀ k₁ h1]; ring

private structure QuadSubPrefix (m d N : ℕ) (lam : ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (y : Fin N → ℝ) (proj : QuadState m d → QuadState m d) (st₀ : QuadState m d)
    (B Δ : ℝ) (n : ℕ) where
  fn : ℝ → QuadState m d
  h0 : fn 0 = st₀
  hderiv : ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) * Δ),
    HasDerivWithinAt fn (quadField lam X y (fn t)) (Icc 0 ((n : ℝ) * Δ)) t
  hbd : ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) * Δ), ‖fn t‖ ≤ B
  hfix : ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) * Δ), proj (fn t) = fn t

/-- Generic closed-subspace invariance for `quadField`: if an idempotent 1-Lipschitz projection
`proj` fixes `st₀` and leaves `quadField (proj ·)` invariant (via coordinate-wise vanishing of
`st - proj st` along `quadField ∘ proj`), then the unique global trajectory satisfies
`proj (st t) = st t` for ALL `t ≥ 0`. -/
private lemma quad_subspace_invariant {m d N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ)
    (proj : QuadState m d → QuadState m d)
    (hproj_norm : ∀ st, ‖proj st‖ ≤ ‖st‖)
    (hproj_sub : ∀ st st', ‖proj st - proj st'‖ ≤ ‖st - st'‖)
    (hfix_step : ∀ (g : ℝ → QuadState m d) (a b : ℝ), a ≤ b →
      (∀ t ∈ Icc a b, HasDerivWithinAt g (quadField lam X y (proj (g t))) (Icc a b) t) →
      proj (g a) = g a →
      ∀ t ∈ Icc a b, proj (g t) = g t)
    {st₀ : QuadState m d} (hproj_st0 : proj st₀ = st₀) :
    ∃ st : ℝ → QuadState m d,
      st 0 = st₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt st (quadField lam X y (st t)) (Ici 0) t) ∧
      (∀ t ≥ 0, proj (st t) = st t) := by
  let Fsub : QuadState m d → QuadState m d := fun st => quadField lam X y (proj st)
  set E₀ := regMSE (powAct 2) lam X y st₀.1 st₀.2
  set B : ℝ := Real.sqrt (2 * E₀ / lam)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  set R : ℝ := B + 1
  have hR_nn : 0 ≤ R := by linarith
  set L : ℝ := quadFieldBd m N lam (xSum X) (ySum y) R
  have hL_nn : 0 ≤ L := by
    dsimp only [L]; unfold quadFieldBd; dsimp only; have := xSum_nonneg X; have := ySum_nonneg y; positivity
  set Δ : ℝ := 1 / (L + 1)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hLΔ_le1 : L * Δ ≤ 1 := by
    dsimp only [Δ]; rw [mul_one_div, div_le_one (by linarith)]; linarith
  have hbd_step : ∀ x : QuadState m d, ‖x‖ ≤ B →
      ∀ t₀ : ℝ, ∃ α : ℝ → QuadState m d, α t₀ = x ∧
        ∀ t ∈ Icc t₀ (t₀ + Δ), HasDerivWithinAt α (Fsub (α t)) (Icc t₀ (t₀ + Δ)) t := by
    intro x hx t₀
    have hsub : Metric.closedBall x (1 : ℝ≥0) ⊆ Metric.closedBall (0 : QuadState m d) R := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖z‖ = ‖(z - x) + x‖ := by abel_nf
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ 1 + B := add_le_add (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz) hx
        _ = R := by dsimp only [R]; ring
    have hp_mem : ∀ z ∈ Metric.closedBall x (1 : ℝ≥0), proj z ∈ Metric.closedBall (0 : QuadState m d) R :=
      fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hproj_norm z).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hz)
    have hpl : IsPicardLindelof (fun _ => Fsub)
        (tmin := t₀) (tmax := t₀ + Δ) ⟨t₀, le_rfl, by linarith⟩
        x 1 0 ⟨L, hL_nn⟩
        ⟨quadFieldLip m N lam (xSum X) (ySum y) R,
          by unfold quadFieldLip; dsimp only; have := xSum_nonneg X; have := ySum_nonneg y; positivity⟩ :=
      IsPicardLindelof.of_time_independent
        (fun z hz => quadField_norm_le_closedBall lam X y hR_nn (hp_mem z hz))
        (LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => by
          have hl := (quadField_lipschitzOnWith_closedBall (m := m) lam X y hR_nn).dist_le_mul
            (proj z) (hp_mem z hz) (proj z') (hp_mem z' hz')
          exact hl.trans (mul_le_mul_of_nonneg_left
            (by simpa [dist_eq_norm] using hproj_sub z z')
            (by unfold quadFieldLip; dsimp only; have := xSum_nonneg X; have := ySum_nonneg y; positivity)))
        (by
          simp only [NNReal.coe_mk, NNReal.coe_one, NNReal.coe_zero, sub_zero,
            add_sub_cancel_left, sub_self, max_eq_left hΔ_pos.le]
          exact hLΔ_le1)
    exact IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ hpl
  let stepFn : ∀ (n : ℕ) (prev : QuadSubPrefix m d N lam X y proj st₀ B Δ n),
      {s : QuadSubPrefix m d N lam X y proj st₀ B Δ (n + 1) // ∀ t ≤ (n : ℝ) * Δ, s.fn t = prev.fn t} :=
    fun n prev => by
      let t₀ : ℝ := (n : ℝ) * Δ
      let t₁ : ℝ := ((n + 1 : ℕ) : ℝ) * Δ
      have ht₀_nn : 0 ≤ t₀ := by dsimp only [t₀]; positivity
      have ht₁_eq : t₁ = t₀ + Δ := by dsimp only [t₀, t₁]; push_cast; ring
      have hex := hbd_step (prev.fn t₀) (prev.hbd t₀ (right_mem_Icc.mpr ht₀_nn)) t₀
      let α : ℝ → QuadState m d := Classical.choose hex
      have hα0 : α t₀ = prev.fn t₀ := (Classical.choose_spec hex).1
      have hαd : ∀ t ∈ Icc t₀ (t₀ + Δ), HasDerivWithinAt α (Fsub (α t)) (Icc t₀ (t₀ + Δ)) t :=
        (Classical.choose_spec hex).2
      have hα_fix : ∀ t ∈ Icc t₀ (t₀ + Δ), proj (α t) = α t :=
        hfix_step α t₀ (t₀ + Δ) (by linarith) hαd
          (by rw [hα0]; exact prev.hfix t₀ (right_mem_Icc.mpr ht₀_nn))
      let h : ℝ → QuadState m d := fun t => if t ≤ t₀ then prev.fn t else α t
      have hh_d : ∀ t ∈ Icc (0 : ℝ) t₁, HasDerivWithinAt h (quadField lam X y (h t)) (Icc 0 t₁) t := by
        have hg := hasDerivWithinAt_glue_Icc (a := 0) (b := t₀) (c := t₁)
          (f' := fun t => quadField lam X y (prev.fn t))
          (g' := fun t => quadField lam X y (α t))
          ht₀_nn (by linarith) hα0.symm (by dsimp only; rw [hα0])
          prev.hderiv
          (fun t ht => by
            have ht' : t ∈ Icc t₀ (t₀ + Δ) := by simpa only [ht₁_eq] using ht
            have hpt : proj (α t) = α t := hα_fix t ht'
            simpa only [Fsub, hpt, ht₁_eq] using hαd t ht')
        intro t ht
        refine (hg t ht).congr_deriv ?_
        by_cases hle : t ≤ t₀ <;> simp [h, hle]
      have hh0 : h 0 = st₀ := by dsimp only [h]; rw [if_pos ht₀_nn]; exact prev.h0
      have hh_fix : ∀ t ∈ Icc (0 : ℝ) t₁, proj (h t) = h t := fun t ht => by
        dsimp only [h]; split_ifs with hle
        · exact prev.hfix t ⟨ht.1, hle⟩
        · exact hα_fix t ⟨le_of_not_ge hle, by simpa only [ht₁_eq] using ht.2⟩
      have hap := quad_Icc_apriori hlam X y (by dsimp only [t₁]; positivity) hh_d
      exact ⟨⟨h, hh0, hh_d, fun t ht => by simpa [hh0, E₀, B] using hap.2.1 t ht, hh_fix⟩,
        fun t ht => by dsimp only [h]; exact if_pos ht⟩
  let base : QuadSubPrefix m d N lam X y proj st₀ B Δ 0 :=
    ⟨fun _ => st₀, rfl,
      fun t ht => by
        have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
        subst ht0
        have : Icc (0 : ℝ) ((0 : ℕ) * Δ) = {0} := by simp
        rw [this, hasDerivWithinAt_iff_tendsto_slope]; simp,
      fun _ _ => norm_state_le_of_regMSE hlam X y st₀ le_rfl,
      fun _ _ => hproj_st0⟩
  let seq : ∀ n : ℕ, QuadSubPrefix m d N lam X y proj st₀ B Δ n :=
    Nat.rec base (fun n prev => (stepFn n prev).val)
  have hseq_agree : ∀ {k n : ℕ}, k ≤ n → ∀ t ≤ (k : ℝ) * Δ, (seq n).fn t = (seq k).fn t := by
    intro k n hkn; induction hkn with
    | refl => intro _ _; rfl
    | @step j hkj ih =>
      intro t ht
      have htj : t ≤ (j : ℝ) * Δ := le_trans ht (mul_le_mul_of_nonneg_right (by exact_mod_cast hkj) hΔ_pos.le)
      rw [(stepFn j (seq j)).property t htj, ih t ht]
  let st : ℝ → QuadState m d := fun t => if t ≤ 0 then st₀ else (seq ⌈t / Δ⌉₊).fn t
  have hst_eq_seq : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) * Δ), st t = (seq n).fn t := by
    intro n t ht
    by_cases ht0 : t ≤ 0
    · have : t = 0 := le_antisymm ht0 ht.1; subst this; simp [st, (seq n).h0]
    · simp only [st, ht0, ↓reduceIte]
      have hm_le_n : ⌈t / Δ⌉₊ ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ hΔ_pos).mpr ht.2)
      have ht_le_m : t ≤ (⌈t / Δ⌉₊ : ℝ) * Δ := (div_le_iff₀ hΔ_pos).mp (Nat.le_ceil (t / Δ))
      exact (hseq_agree hm_le_n t ht_le_m).symm
  refine ⟨st, by simp [st], ?_, ?_⟩
  · intro t ht
    set n : ℕ := ⌈t / Δ⌉₊ + 1
    have ht_lt : t < (n : ℝ) * Δ :=
      (div_lt_iff₀ hΔ_pos).mp (by dsimp only [n]; push_cast; linarith [Nat.le_ceil (t / Δ)])
    have hmem : t ∈ Icc (0 : ℝ) ((n : ℝ) * Δ) := ⟨ht, ht_lt.le⟩
    have hd_Ici : HasDerivWithinAt (seq n).fn (quadField lam X y ((seq n).fn t)) (Ici 0) t :=
      ((seq n).hderiv t hmem).mono_of_mem_nhdsWithin (by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht_lt), self_mem_nhdsWithin] with x hx hxi
        exact ⟨hxi, hx.le⟩)
    rw [hst_eq_seq n t hmem]
    refine hd_Ici.congr_of_eventuallyEq ?_ (hst_eq_seq n t hmem)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht_lt), self_mem_nhdsWithin] with x hx hxi
    exact hst_eq_seq n x ⟨hxi, hx.le⟩
  · intro t ht
    set n : ℕ := ⌈t / Δ⌉₊ + 1
    have ht_le : t ≤ (n : ℝ) * Δ :=
      (div_le_iff₀ hΔ_pos).mp (by dsimp only [n]; push_cast; linarith [Nat.le_ceil (t / Δ)])
    rw [hst_eq_seq n t ⟨ht, ht_le⟩]; exact (seq n).hfix t ⟨ht, ht_le⟩

private lemma quad_axisAligned_invariant {m d N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {X : Matrix (Fin d) (Fin N) ℝ} (hX : ∀ α : Fin N, ∃ k₀ : Fin d, ∀ k : Fin d, k ≠ k₀ → X k α = 0)
    (y : Fin N → ℝ) {ι : Fin m → Fin d} (hι : Function.Injective ι)
    {st₀ : QuadState m d} (hW₀ : ∀ j k, k ≠ ι j → st₀.2 j k = 0) :
    ∃ st : ℝ → QuadState m d,
      st 0 = st₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt st (quadField lam X y (st t)) (Ici 0) t) ∧
      (∀ t ≥ 0, ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ((st t).2 * ((st t).2)ᵀ) j₁ j₂ = 0) := by
  let proj : QuadState m d → QuadState m d :=
    fun st => (st.1, Matrix.of fun j k => if k = ι j then st.2 j k else 0)
  have hzero_field : ∀ st j k, k ≠ ι j → (quadField lam X y (proj st)).2 j k = 0 := fun st j k hne => by
    rw [quadField_snd_eq]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply]
    have hps : (proj st).2 j k = 0 := by simp [proj, hne]
    rw [hps, mul_zero, sub_zero]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : r = ι j
    · subst hr; rw [quadResMat_diag_of_axisAligned hX y (proj st).1 (proj st).2 hne.symm, mul_zero]
    · have hpr : ∑ j' : Fin m, (if j = j' then (proj st).1 j else 0) * (proj st).2 j' r = 0 := by
        rw [Finset.sum_eq_single j]
        · simp [proj, hr]
        · intro j' _ hne'; simp [Ne.symm hne']
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hpr, zero_mul]
  obtain ⟨st, h0, hd, hfix⟩ := quad_subspace_invariant hlam X y proj
    (fun st => by
      rw [norm_state_le_iff (norm_nonneg st)]
      have ⟨ha, hW⟩ := (norm_state_le_iff (norm_nonneg st)).mp le_rfl
      refine ⟨ha, fun j k => ?_⟩
      change |if k = ι j then st.2 j k else 0| ≤ ‖st‖
      split_ifs
      · exact hW j k
      · simp [norm_nonneg])
    (fun st st' => by
      rw [norm_state_le_iff (norm_nonneg (st - st'))]
      have ⟨ha, hW⟩ := (norm_state_le_iff (norm_nonneg (st - st'))).mp le_rfl
      refine ⟨ha, fun j k => ?_⟩
      change |(if k = ι j then st.2 j k else 0) - (if k = ι j then st'.2 j k else 0)| ≤ ‖st - st'‖
      split_ifs
      · exact hW j k
      · simp [norm_nonneg])
    (fun g a b hab hg hga t ht => by
      dsimp only [proj]
      refine Prod.ext rfl ?_
      ext j k; change (if k = ι j then (g t).2 j k else 0) = (g t).2 j k
      split_ifs with hk
      · rfl
      · have hga_jk : (g a).2 j k = 0 := by
          have := congr_fun (congr_fun (congrArg Prod.snd hga) j) k
          simpa [proj, hk] using this.symm
        have hc : ContinuousOn (fun s => (g s).2 j k) (Icc a t) := fun s hs =>
          ((hasDerivWithinAt_mat_apply
            ((hg s ⟨hs.1, hs.2.trans ht.2⟩).snd) j k).mono
              (Icc_subset_Icc le_rfl ht.2)).continuousWithinAt
        have hd0 : ∀ s ∈ Ioo a t, HasDerivAt (fun τ => (g τ).2 j k) 0 s := fun s hs => by
          have h1 := hasDerivAt_mat_apply
            ((hg s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩).hasDerivAt
              (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).snd j k
          simpa [hzero_field (g s) j k hk] using h1
        have hle1 := le_of_hasDerivAt_nonpos_except_finset ∅ ht.1 hc fun s hs _ => ⟨0, hd0 s hs, le_rfl⟩
        have hle2 := le_of_hasDerivAt_nonpos_except_finset (f := fun s => -(g s).2 j k) ∅ ht.1 hc.neg
          fun s hs _ => ⟨0, (hd0 s hs).neg.congr_deriv neg_zero, le_rfl⟩
        linarith)
    (st₀ := st₀)
    (by
      dsimp only [proj]
      refine Prod.ext rfl ?_
      ext j k; change (if k = ι j then st₀.2 j k else 0) = st₀.2 j k
      split_ifs with h
      · rfl
      · exact (hW₀ j k h).symm)
  refine ⟨st, h0, hd, fun t ht j₁ j₂ hne => ?_⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hz : ∀ j k', k' ≠ ι j → (st t).2 j k' = 0 := fun j k' hk' => by
    have := congr_fun (congr_fun (congrArg Prod.snd (hfix t ht)) j) k'
    simpa [proj, hk'] using this.symm
  by_cases h1 : k = ι j₁
  · rw [hz j₂ k (by rw [h1]; exact fun he => hne (hι he)), mul_zero]
  · rw [hz j₁ k h1, zero_mul]

/-- **Unconditional `O(d)`-Frame-Aligned Dynamic `e^{-2λt}` NFA Decay**:
For ANY `Q ∈ O(d)`, ANY whitened `Q`-frame-aligned data `X` (`Σ_X = I_d`), ANY `λ > 0`,
and ANY `(a₀, W₀)` with rows along distinct frame axes `ι j` (ZERO balance assumption,
discharging ALL hypotheses of `M53.quad_orth_coercive_nfa_decay`!), the unique global
trajectory preserves row orthogonality for ALL `t ≥ 0` and satisfies:
`‖2 AGOP(t) - M₁(t)³‖_F ≤ e^{-2 λ t} (2 E₀ / λ)² C₀` for ALL `t ≥ 0`! -/
theorem quad_aligned_uncond_nfa_decay {m d N : ℕ} {lam C0 : ℝ} (hlam : 0 < lam)
    {X : Matrix (Fin d) (Fin N) ℝ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsFrameAligned X Q) (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1)
    (y : Fin N → ℝ) {ι : Fin m → Fin d} {st₀ : QuadState m d}
    (hrow : IsRowFrameAligned st₀.2 Q ι)
    (hC0_nn : 0 ≤ C0) (hC0 : ∀ j : Fin m, |degImb 2 st₀.1 st₀.2 j| ≤ C0) :
    let E₀ := regMSE (powAct 2) lam X y st₀.1 st₀.2
    ∃ st : ℝ → QuadState m d,
      st 0 = st₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt st (quadField lam X y (st t)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt st (quadField lam X y (st t)) t) ∧
      (∀ t ≥ 0, ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ((st t).2 * ((st t).2)ᵀ) j₁ j₂ = 0) ∧
      (∀ t ≥ 0,
        frobNorm ((2 : ℝ) • nlAGOP (powAct 2) (st t).1 (st t).2 X -
          featGram (st t).2 * featGram (st t).2 * featGram (st t).2) ≤
        Real.exp (-2 * lam * t) * (2 * E₀ / lam) ^ 2 * C0) ∧
      (∀ u : ℝ → QuadState m d, u 0 = st₀ →
        (∀ t ≥ 0, HasDerivWithinAt u (quadField lam X y (u t)) (Ici 0) t) →
        ∀ t ≥ 0, u t = st t) := by
  intro E₀
  have hQ := hX.1
  let X' := Qᵀ * X
  let st₀' : QuadState m d := (st₀.1, st₀.2 * Q)
  obtain ⟨st', hst'0, hst'd, hst'orth⟩ :=
    quad_axisAligned_invariant (st₀ := st₀') hlam hX.2 y hrow.1 hrow.2
  let st : ℝ → QuadState m d := fun t => ((st' t).1, (st' t).2 * Qᵀ)
  have hst0 : st 0 = st₀ := by
    dsimp only [st]
    refine Prod.ext ?_ ?_
    · have h1 := congrArg Prod.fst hst'0; exact h1
    · change (st' 0).2 * Qᵀ = st₀.2
      rw [hst'0]; change st₀.2 * Q * Qᵀ = st₀.2; rw [Matrix.mul_assoc, hQ.2, Matrix.mul_one]
  have hst_d_Ici : ∀ t ≥ 0, HasDerivWithinAt st (quadField lam X y (st t)) (Ici 0) t := by
    intro t ht
    have hmul : HasDerivWithinAt (fun s => (st' s).2 * Qᵀ)
        ((quadField lam X' y (st' t)).2 * Qᵀ) (Ici 0) t := by
      refine hasDerivWithinAt_mat_of_entries fun j k => ?_
      change HasDerivWithinAt (fun s => ∑ r : Fin d, (st' s).2 j r * Qᵀ r k) _ (Ici 0) t
      have hs := HasDerivWithinAt.fun_sum fun r (_ : r ∈ Finset.univ) =>
        (hasDerivWithinAt_mat_apply (hst'd t ht).snd j r).mul_const (Qᵀ r k)
      simpa [Matrix.mul_apply] using hs
    have hpair : HasDerivWithinAt st
        ((quadField lam X' y (st' t)).1, (quadField lam X' y (st' t)).2 * Qᵀ) (Ici 0) t := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      exact Filter.Tendsto.prodMk_nhds
        (hasDerivWithinAt_iff_tendsto_slope.mp (hst'd t ht).fst)
        (hasDerivWithinAt_iff_tendsto_slope.mp hmul)
    have heq : quadField lam X' y (st' t) =
        ((quadField lam X y (st t)).1, (quadField lam X y (st t)).2 * Q) := by
      have hback : st' t = ((st t).1, (st t).2 * Q) := by
        dsimp only [st]
        refine Prod.ext rfl ?_
        change (st' t).2 = (st' t).2 * Qᵀ * Q
        rw [Matrix.mul_assoc, hQ.1, Matrix.mul_one]
      rw [hback]; exact quadField_orth_equivariant lam X y hQ (st t)
    refine hpair.congr_deriv ?_
    refine Prod.ext ?_ ?_
    · have h1 := congrArg Prod.fst heq; exact h1
    · rw [congrArg Prod.snd heq, Matrix.mul_assoc, hQ.2, Matrix.mul_one]
  have hst_d_pos : ∀ t > 0, HasDerivAt st (quadField lam X y (st t)) t :=
    fun t ht => (hst_d_Ici t ht.le).hasDerivAt (Ici_mem_nhds ht)
  obtain ⟨stU, hstU0, hstUd, _, _, _, _, hstU_uniq⟩ :=
    quad_regMSE_gf_exists_unique_forward hlam X y st₀
  have hst_eq_stU : ∀ t ≥ 0, st t = stU t := hstU_uniq st hst0 hst_d_Ici
  have hst_uniq : ∀ u : ℝ → QuadState m d, u 0 = st₀ →
      (∀ t ≥ 0, HasDerivWithinAt u (quadField lam X y (u t)) (Ici 0) t) →
      ∀ t ≥ 0, u t = st t := fun u hu0 hud t ht =>
    (hstU_uniq u hu0 hud t ht).trans (hst_eq_stU t ht).symm
  have hst_orth : ∀ t ≥ 0, ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ((st t).2 * ((st t).2)ᵀ) j₁ j₂ = 0 := by
    intro t ht j₁ j₂ hne
    have hG : (st t).2 * ((st t).2)ᵀ = (st' t).2 * ((st' t).2)ᵀ := by
      change (st' t).2 * Qᵀ * ((st' t).2 * Qᵀ)ᵀ = _
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc (st' t).2 * Qᵀ * (Q * ((st' t).2)ᵀ)
          = (st' t).2 * (Qᵀ * Q) * ((st' t).2)ᵀ := by simp only [Matrix.mul_assoc]
        _ = (st' t).2 * ((st' t).2)ᵀ := by rw [hQ.1, Matrix.mul_one]
    rw [hG]; exact hst'orth t ht j₁ j₂ hne
  have hap_all : ∀ t ≥ 0,
      regMSE (powAct 2) lam X y (st t).1 (st t).2 ≤ E₀ ∧
      (∀ j : Fin m, degImb 2 (st t).1 (st t).2 j =
        Real.exp (-2 * lam * t) * degImb 2 st₀.1 st₀.2 j) := fun t ht => by
    have hap := quad_Icc_apriori hlam X y ht fun s hs => (hst_d_Ici s hs.1).mono Icc_subset_Ici_self
    exact ⟨by simpa only [hst0] using hap.1 t ⟨ht, le_rfl⟩,
      fun j => by simpa only [hst0] using hap.2.2 t ⟨ht, le_rfl⟩ j⟩
  refine ⟨st, hst0, hst_d_Ici, hst_d_pos, hst_orth, ?_, hst_uniq⟩
  intro t ht
  have ⟨hE_t, hdec⟩ := hap_all t ht
  have hW_bd : frobNorm (st t).2 ^ 2 ≤ 2 * E₀ / lam :=
    (regMSE_coercive_weight_bounds (powAct 2) hlam X y (st t).1 (st t).2 hE_t).2.1
  have hdiagG : (st t).2 * ((st t).2)ᵀ =
      Matrix.diagonal (fun j : Fin m => ∑ k : Fin d, (st t).2 j k ^ 2) := by
    ext j₁ j₂
    by_cases h : j₁ = j₂
    · subst h; simp [Matrix.mul_apply, sq]
    · simp [Matrix.diagonal_apply_ne _ h, hst_orth t ht j₁ j₂ h]
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun j : Fin m =>
    degImb 2 st₀.1 st₀.2 j * ∑ k : Fin d, (st t).2 j k ^ 2)
  have hmat_eq : (2 : ℝ) • nlAGOP (powAct 2) (st t).1 (st t).2 X -
      featGram (st t).2 * featGram (st t).2 * featGram (st t).2 =
      (-Real.exp (-2 * lam * t)) • (((st t).2)ᵀ * D * (st t).2) := by
    rw [quad_agop_exact_factorization, hwhite, Matrix.mul_one]
    have hM3 : featGram (st t).2 * featGram (st t).2 * featGram (st t).2 =
        ((st t).2)ᵀ * (((st t).2 * ((st t).2)ᵀ) * ((st t).2 * ((st t).2)ᵀ)) * (st t).2 := by
      unfold featGram; simp only [Matrix.mul_assoc]
    rw [hM3, show (2 : ℝ) • (((st t).2)ᵀ * (Matrix.diagonal (st t).1 * ((st t).2 * ((st t).2)ᵀ) *
        Matrix.diagonal (st t).1) * (st t).2) =
        ((st t).2)ᵀ * ((2 : ℝ) • (Matrix.diagonal (st t).1 * ((st t).2 * ((st t).2)ᵀ) *
        Matrix.diagonal (st t).1)) * (st t).2 by simp [Matrix.mul_smul, Matrix.smul_mul]]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    have hmid : (2 : ℝ) • (Matrix.diagonal (st t).1 * ((st t).2 * ((st t).2)ᵀ) *
          Matrix.diagonal (st t).1) -
        ((st t).2 * ((st t).2)ᵀ) * ((st t).2 * ((st t).2)ᵀ) =
        (-Real.exp (-2 * lam * t)) • D := by
      rw [hdiagG, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      ext j₁ j₂
      by_cases h : j₁ = j₂
      · subst h
        simp only [D, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
        have hd := hdec j₁
        have h2a : 2 * (st t).1 j₁ ^ 2 - ∑ k : Fin d, (st t).2 j₁ k ^ 2 =
            -Real.exp (-2 * lam * t) * degImb 2 st₀.1 st₀.2 j₁ := by
          unfold degImb at hd ⊢; push_cast at hd ⊢; linarith
        calc 2 * (((st t).1 j₁ * ∑ k : Fin d, (st t).2 j₁ k ^ 2) * (st t).1 j₁) -
              (∑ k : Fin d, (st t).2 j₁ k ^ 2) * ∑ k : Fin d, (st t).2 j₁ k ^ 2
            = (2 * (st t).1 j₁ ^ 2 - ∑ k : Fin d, (st t).2 j₁ k ^ 2) *
                ∑ k : Fin d, (st t).2 j₁ k ^ 2 := by ring
          _ = -Real.exp (-2 * lam * t) *
                (degImb 2 st₀.1 st₀.2 j₁ * ∑ k : Fin d, (st t).2 j₁ k ^ 2) := by
              rw [h2a]; ring
      · simp [D, Matrix.diagonal_apply_ne _ h]
    rw [hmid, Matrix.mul_smul, Matrix.smul_mul]
  have hsmul : ∀ (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ), frobNorm (c • A) = |c| * frobNorm A := by
    intro c A
    have hsq : frobNorm (c • A) ^ 2 = (|c| * frobNorm A) ^ 2 := by
      rw [frobNorm_sq_eq_sum, mul_pow, sq_abs, frobNorm_sq_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
          simp [Matrix.smul_apply, smul_eq_mul]; ring
    have hs := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (mul_nonneg (abs_nonneg _) (frobNorm_nonneg _))] at hs
  rw [hmat_eq, hsmul, abs_neg, abs_of_pos (Real.exp_pos _)]
  have hD_le : frobNorm D ≤ C0 * frobNorm (st t).2 ^ 2 := by
    have hsq : frobNorm D ^ 2 ≤ (C0 * frobNorm (st t).2 ^ 2) ^ 2 := by
      rw [frobNorm_sq_eq_sum, mul_pow, frobNorm_sq_eq_sum]
      have hdiag_sum : ∑ i : Fin m, ∑ j : Fin m, D i j ^ 2 =
          ∑ j : Fin m, (degImb 2 st₀.1 st₀.2 j * ∑ k : Fin d, (st t).2 j k ^ 2) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by
          rw [Finset.sum_eq_single j]
          · simp [D]
          · intro j' _ hne; simp [D, Matrix.diagonal_apply_ne _ (Ne.symm hne)]
          · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hdiag_sum]
      have h1 : ∑ j : Fin m, (degImb 2 st₀.1 st₀.2 j * ∑ k : Fin d, (st t).2 j k ^ 2) ^ 2 ≤
          C0 ^ 2 * ∑ j : Fin m, (∑ k : Fin d, (st t).2 j k ^ 2) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
        have hsq_c : degImb 2 st₀.1 st₀.2 j ^ 2 ≤ C0 ^ 2 := by
          rw [← sq_abs (degImb 2 st₀.1 st₀.2 j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hC0 j) 2
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hsq_c (sq_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (sq_nonneg C0))
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (mul_nonneg hC0_nn (sq_nonneg _))] at hs
  have hW4 : frobNorm (st t).2 ^ 4 ≤ (2 * E₀ / lam) ^ 2 := by
    calc frobNorm (st t).2 ^ 4 = (frobNorm (st t).2 ^ 2) ^ 2 := by ring
      _ ≤ (2 * E₀ / lam) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hW_bd 2
  calc Real.exp (-2 * lam * t) * frobNorm (((st t).2)ᵀ * D * (st t).2)
      ≤ Real.exp (-2 * lam * t) * (frobNorm (st t).2 ^ 2 * frobNorm D) :=
        mul_le_mul_of_nonneg_left (frobNorm_wt_mul_mul_le (st t).2 D) (Real.exp_pos _).le
    _ ≤ Real.exp (-2 * lam * t) * (frobNorm (st t).2 ^ 2 * (C0 * frobNorm (st t).2 ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD_le (sq_nonneg _)) (Real.exp_pos _).le
    _ = Real.exp (-2 * lam * t) * frobNorm (st t).2 ^ 4 * C0 := by ring
    _ ≤ Real.exp (-2 * lam * t) * (2 * E₀ / lam) ^ 2 * C0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW4 (Real.exp_pos _).le) hC0_nn

/-! ### 5. Exact Sharp Obstruction: Whitened Balanced Init Breaks Orthogonality -/

/-- On whitened `X = √2 I₂, y = ![2, 0]`, starting from exact `1 : 2`-balanced orthogonal rows
`a₀ = ![1, 1], W₀ = ![![1, 1], ![-1, 1]]` (`W₀ W₀ᵀ = 2 I₂`, `degImb 2 = 0`), for ALL `λ > 0`:
the unique global trajectory satisfies `d/dt|_{t=0⁺} (w₀ᵀ w₁) = -8 < 0` and strictly leaves
the orthogonal manifold on `(0, δ)`! -/
theorem quad_orth_not_invariant_counterexample {lam : ℝ} (hlam : 0 < lam) :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let y : Fin 2 → ℝ := ![2, 0]
    let st₀ : QuadState 2 2 := (![1, 1], ![![1, 1], ![-1, 1]])
    (2 : ℝ)⁻¹ • (X * Xᵀ) = 1 ∧
    (st₀.2 * st₀.2ᵀ) 0 1 = 0 ∧
    (∀ j : Fin 2, degImb 2 st₀.1 st₀.2 j = 0) ∧
    ∃ st : ℝ → QuadState 2 2,
      st 0 = st₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt st (quadField lam X y (st t)) (Ici 0) t) ∧
      HasDerivWithinAt (fun s => ((st s).2 * ((st s).2)ᵀ) 0 1) (-8) (Ici 0) 0 ∧
      ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, ((st t).2 * ((st t).2)ᵀ) 0 1 < 0 := by
  intro X y st₀
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hwhite : (2 : ℝ)⁻¹ • (X * Xᵀ) = 1 := by
    simp only [X, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one,
      smul_smul]
    rw [show (2 : ℝ)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) = 1 by nlinarith [hsq2], one_smul]
  have horth0 : (st₀.2 * st₀.2ᵀ) 0 1 = 0 := by
    simp [st₀, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  have hbal0 : ∀ j : Fin 2, degImb 2 st₀.1 st₀.2 j = 0 := fun j => by
    fin_cases j <;> simp [degImb, st₀, Fin.sum_univ_two] <;> norm_num
  obtain ⟨st, hst0, hstd, _, _, _, _, _⟩ := quad_regMSE_gf_exists_unique_forward hlam X y st₀
  have hW_d : ∀ j k, HasDerivWithinAt (fun s => (st s).2 j k)
      ((quadField lam X y st₀).2 j k) (Ici 0) 0 := fun j k => by
    simpa only [hst0] using hasDerivWithinAt_mat_apply (hstd 0 le_rfl).snd j k
  have hG_d : HasDerivWithinAt (fun s => ((st s).2 * ((st s).2)ᵀ) 0 1)
      (∑ k : Fin 2, ((quadField lam X y st₀).2 0 k * st₀.2 1 k +
        st₀.2 0 k * (quadField lam X y st₀).2 1 k)) (Ici 0) 0 := by
    have hfun : (fun s => ((st s).2 * ((st s).2)ᵀ) 0 1) =
        fun s => ∑ k : Fin 2, (st s).2 0 k * (st s).2 1 k :=
      funext fun _ => by simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hfun]
    exact HasDerivWithinAt.fun_sum fun k _ => by
      simpa only [hst0] using (hW_d 0 k).mul (hW_d 1 k)
  have hval : ∑ k : Fin 2, ((quadField lam X y st₀).2 0 k * st₀.2 1 k +
      st₀.2 0 k * (quadField lam X y st₀).2 1 k) = -8 := by
    have hf0 : nlEval (powAct 2) st₀.1 st₀.2 X 0 = 2 := by
      unfold nlEval nlPreAct
      simp [powAct2_eq, Fin.sum_univ_two, Matrix.mul_apply, X, st₀, Matrix.one_apply]
      nlinarith [hsq2]
    have hf1 : nlEval (powAct 2) st₀.1 st₀.2 X 1 = 2 := by
      unfold nlEval nlPreAct
      simp [powAct2_eq, Fin.sum_univ_two, Matrix.mul_apply, X, st₀, Matrix.one_apply]
      nlinarith [hsq2]
    have hU : ∀ k₁ k₂ : Fin 2, quadResMat X y st₀.1 st₀.2 k₁ k₂ =
        if k₁ = 1 ∧ k₂ = 1 then -4 else 0 := fun k₁ k₂ => by
      unfold quadResMat; simp only [Matrix.of_apply, Fin.sum_univ_two, hf0, hf1, y, X,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      fin_cases k₁ <;> fin_cases k₂ <;> simp
      nlinarith [hsq2]
    simp_rw [quadField_snd_eq]
    simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.diagonal_apply, hU, st₀]
    simp; ring
  have hGd8 : HasDerivWithinAt (fun s => ((st s).2 * ((st s).2)ᵀ) 0 1) (-8) (Ici 0) 0 :=
    hval ▸ hG_d
  have hneg : ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, ((st t).2 * ((st t).2)ᵀ) 0 1 < 0 := by
    have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hGd8)
    have hlt := (tendsto_order.mp ht).2 0 (by norm_num : (-8 : ℝ) < 0)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt
    obtain ⟨δ, hδ_pos, hball⟩ := hlt
    refine ⟨δ, hδ_pos, fun t ht_mem => ?_⟩
    have hdist : dist t 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos ht_mem.1]; exact ht_mem.2
    have hmem : t ∈ Ici (0 : ℝ) \ {0} := ⟨ht_mem.1.le, ht_mem.1.ne'⟩
    have hsl := hball hdist hmem
    rw [slope_def_field, hst0, horth0, sub_zero, sub_zero, div_lt_iff₀ ht_mem.1, zero_mul] at hsl
    exact hsl
  exact ⟨hwhite, horth0, hbal0, st, hst0, hstd, hGd8, hneg⟩

/-! ### 6. Shared-Axis `1/m` NFA Law & Dynamic Decay (Zero Alignment Assumption!) -/

/-- Exact static `1/m` NFA law for `m ≥ 1` identical `1 : 2`-balanced neurons on ANY whitened
dataset `Σ_X = I_d`: **`2 • AGOP = (1 / m) • M₁³`**! -/
theorem quad_dup_axis_nfa_law {m d N : ℕ} (hm : 0 < m)
    (α : ℝ) (w : Fin d → ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1)
    (hbal : (∑ k : Fin d, w k ^ 2) = 2 * α ^ 2) :
    let a : Fin m → ℝ := fun _ => α
    let W : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun _ k => w k
    (2 : ℝ) • nlAGOP (powAct 2) a W X = (1 / (m : ℝ)) • (featGram W * featGram W * featGram W) := by
  intro a W
  have hmp : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [quad_agop_exact_factorization, hwhite, Matrix.mul_one]
  set nw := ∑ k : Fin d, w k ^ 2
  have hG : W * Wᵀ = Matrix.of fun _ _ => nw := by
    ext j₁ j₂; simp [W, Matrix.mul_apply, Matrix.transpose_apply, sq, nw]
  have hM3 : featGram W * featGram W * featGram W = Wᵀ * ((W * Wᵀ) * (W * Wᵀ)) * W := by
    unfold featGram; simp only [Matrix.mul_assoc]
  rw [hM3, show (2 : ℝ) • (Wᵀ * (Matrix.diagonal a * (W * Wᵀ) * Matrix.diagonal a) * W) =
      Wᵀ * ((2 : ℝ) • (Matrix.diagonal a * (W * Wᵀ) * Matrix.diagonal a)) * W by
        simp [Matrix.mul_smul, Matrix.smul_mul],
    show (1 / (m : ℝ)) • (Wᵀ * ((W * Wᵀ) * (W * Wᵀ)) * W) =
      Wᵀ * ((1 / (m : ℝ)) • ((W * Wᵀ) * (W * Wᵀ))) * W by
        simp [Matrix.mul_smul, Matrix.smul_mul]]
  congr 1; congr 1; ext j₁ j₂
  rw [hG]; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.of_apply, a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_eq_single j₂]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single j₁]
    · simp only [↓reduceIte]; rw [show nw = 2 * α ^ 2 from hbal]; field_simp [hmp]
    · intro j' _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ j₁)).elim
  · intro j' _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ j₂)).elim

/-- Dynamic shared-axis `e^{-2λt}` NFA decay toward **`(1 / m) • M₁(t)³`** on ANY whitened
dataset `Σ_X = I_d` (ZERO alignment or balance assumption!). -/
theorem quad_dup_axis_dynamic_nfa_decay {m d N : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (X : Matrix (Fin d) (Fin N) ℝ) (hwhite : (N : ℝ)⁻¹ • (X * Xᵀ) = 1)
    (y : Fin N → ℝ) (α₀ : ℝ) (w₀ : Fin d → ℝ) :
    let st₀ : QuadState m d := (fun _ => α₀, Matrix.of fun _ k => w₀ k)
    let E₀ := regMSE (powAct 2) lam X y st₀.1 st₀.2
    let c₀ := (∑ k : Fin d, w₀ k ^ 2) - 2 * α₀ ^ 2
    ∃ st : ℝ → QuadState m d,
      st 0 = st₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt st (quadField lam X y (st t)) (Ici 0) t) ∧
      (∀ t ≥ 0, ∀ j : Fin m, (st t).1 j = (st t).1 ⟨0, hm⟩ ∧ (st t).2 j = (st t).2 ⟨0, hm⟩) ∧
      (∀ t ≥ 0,
        frobNorm ((2 : ℝ) • nlAGOP (powAct 2) (st t).1 (st t).2 X -
          (1 / (m : ℝ)) • (featGram (st t).2 * featGram (st t).2 * featGram (st t).2)) ≤
        Real.exp (-2 * lam * t) * (2 * E₀ / lam) ^ 2 * |c₀|) := by
  intro st₀ E₀ c₀
  have hmp : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let j0 : Fin m := ⟨0, hm⟩
  let proj : QuadState m d → QuadState m d :=
    fun st => (fun _ => st.1 j0, Matrix.of fun _ k => st.2 j0 k)
  have hF_const : ∀ st : QuadState m d, ∀ j : Fin m,
      (quadField lam X y (proj st)).1 j = (quadField lam X y (proj st)).1 j0 ∧
      (quadField lam X y (proj st)).2 j = (quadField lam X y (proj st)).2 j0 := fun _ _ =>
    ⟨rfl, rfl⟩
  obtain ⟨st, hst0, hstd, hfix⟩ := quad_subspace_invariant hlam X y proj
    (fun st => by
      rw [norm_state_le_iff (norm_nonneg st)]
      have ⟨ha, hW⟩ := (norm_state_le_iff (norm_nonneg st)).mp le_rfl
      exact ⟨fun _ => ha j0, fun _ k => hW j0 k⟩)
    (fun st st' => by
      rw [norm_state_le_iff (norm_nonneg (st - st'))]
      have ⟨ha, hW⟩ := (norm_state_le_iff (norm_nonneg (st - st'))).mp le_rfl
      exact ⟨fun _ => ha j0, fun _ k => hW j0 k⟩)
    (fun g a b _ hg hga t ht => by
      have ha_eq : ∀ j : Fin m, (g t).1 j = (g t).1 j0 := fun j => by
        have hga_j : (g a).1 j - (g a).1 j0 = 0 := by
          have := congrFun (congrArg Prod.fst hga) j; dsimp only [proj] at this; linarith
        have hc : ContinuousOn (fun s => (g s).1 j - (g s).1 j0) (Icc a t) := fun s hs =>
          (((hasDerivWithinAt_pi.mp (hg s ⟨hs.1, hs.2.trans ht.2⟩).fst j).sub
            (hasDerivWithinAt_pi.mp (hg s ⟨hs.1, hs.2.trans ht.2⟩).fst j0)).mono
              (Icc_subset_Icc le_rfl ht.2)).continuousWithinAt
        have hd0 : ∀ s ∈ Ioo a t, HasDerivAt (fun τ => (g τ).1 j - (g τ).1 j0) 0 s := fun s hs => by
          have hd := (hg s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩).hasDerivAt
            (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
          have hsub := (hasDerivAt_pi.mp hd.fst j).sub (hasDerivAt_pi.mp hd.fst j0)
          exact hsub.congr_deriv (by linarith [(hF_const (g s) j).1])
        have h1 := le_of_hasDerivAt_nonpos_except_finset ∅ ht.1 hc fun s hs _ => ⟨0, hd0 s hs, le_rfl⟩
        have h2 := le_of_hasDerivAt_nonpos_except_finset (f := fun s => -((g s).1 j - (g s).1 j0)) ∅ ht.1 hc.neg
          fun s hs _ => ⟨0, (hd0 s hs).neg.congr_deriv neg_zero, le_rfl⟩
        linarith
      have hW_eq : ∀ j k, (g t).2 j k = (g t).2 j0 k := fun j k => by
        have hga_jk : (g a).2 j k - (g a).2 j0 k = 0 := by
          have := congr_fun (congr_fun (congrArg Prod.snd hga) j) k
          dsimp only [proj, Matrix.of_apply] at this; linarith
        have hc : ContinuousOn (fun s => (g s).2 j k - (g s).2 j0 k) (Icc a t) := fun s hs =>
          (((hasDerivWithinAt_mat_apply (hg s ⟨hs.1, hs.2.trans ht.2⟩).snd j k).sub
            (hasDerivWithinAt_mat_apply (hg s ⟨hs.1, hs.2.trans ht.2⟩).snd j0 k)).mono
              (Icc_subset_Icc le_rfl ht.2)).continuousWithinAt
        have hd0 : ∀ s ∈ Ioo a t, HasDerivAt (fun τ => (g τ).2 j k - (g τ).2 j0 k) 0 s := fun s hs => by
          have hd := (hg s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩).hasDerivAt
            (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
          have hsub := (hasDerivAt_mat_apply hd.snd j k).sub
            (hasDerivAt_mat_apply hd.snd j0 k)
          exact hsub.congr_deriv (by linarith [congrFun (hF_const (g s) j).2 k])
        have h1 := le_of_hasDerivAt_nonpos_except_finset ∅ ht.1 hc fun s hs _ => ⟨0, hd0 s hs, le_rfl⟩
        have h2 := le_of_hasDerivAt_nonpos_except_finset (f := fun s => -((g s).2 j k - (g s).2 j0 k)) ∅ ht.1 hc.neg
          fun s hs _ => ⟨0, (hd0 s hs).neg.congr_deriv neg_zero, le_rfl⟩
        linarith
      apply Prod.ext
      · funext j; exact (ha_eq j).symm
      · ext j k; exact (hW_eq j k).symm)
    (st₀ := st₀)
    (by
      dsimp only [proj, st₀]
      apply Prod.ext <;> ext <;> rfl)
  refine ⟨st, hst0, hstd,
    fun t ht j => ⟨(congrFun (congrArg Prod.fst (hfix t ht)) j).symm,
      (congrFun (congrArg Prod.snd (hfix t ht)) j).symm⟩, ?_⟩
  intro t ht
  have hap := quad_Icc_apriori hlam X y ht fun s hs => (hstd s hs.1).mono Icc_subset_Ici_self
  have hE_t : regMSE (powAct 2) lam X y (st t).1 (st t).2 ≤ E₀ := by
    simpa only [hst0] using hap.1 t ⟨ht, le_rfl⟩
  have hW_bd : frobNorm (st t).2 ^ 2 ≤ 2 * E₀ / lam :=
    (regMSE_coercive_weight_bounds (powAct 2) hlam X y (st t).1 (st t).2 hE_t).2.1
  have himb : degImb 2 (st t).1 (st t).2 j0 = Real.exp (-2 * lam * t) * c₀ := by
    have h1 := hap.2.2 t ⟨ht, le_rfl⟩ j0
    simpa [hst0, degImb, st₀, c₀] using h1
  set α := (st t).1 j0
  set w : Fin d → ℝ := fun k => (st t).2 j0 k
  set nw := ∑ k : Fin d, w k ^ 2
  have hW_eq : ∀ j k, (st t).2 j k = w k := fun j k =>
    (congr_fun (congr_fun (congrArg Prod.snd (hfix t ht)) j) k).symm
  have ha_eq : ∀ j, (st t).1 j = α := fun j =>
    (congrFun (congrArg Prod.fst (hfix t ht)) j).symm
  have hdiff : (2 : ℝ) • nlAGOP (powAct 2) (st t).1 (st t).2 X -
      (1 / (m : ℝ)) • (featGram (st t).2 * featGram (st t).2 * featGram (st t).2) =
      (-Real.exp (-2 * lam * t) * c₀ * (m : ℝ) ^ 2 * nw) • Matrix.of (fun k₁ k₂ => w k₁ * w k₂) := by
    rw [quad_agop_exact_factorization, hwhite, Matrix.mul_one]
    have hM3 : featGram (st t).2 * featGram (st t).2 * featGram (st t).2 =
        (st t).2ᵀ * (((st t).2 * (st t).2ᵀ) * ((st t).2 * (st t).2ᵀ)) * (st t).2 := by
      unfold featGram; simp only [Matrix.mul_assoc]
    rw [hM3]
    have hG : (st t).2 * (st t).2ᵀ = Matrix.of fun _ _ => nw := by
      ext j₁ j₂; simp [Matrix.mul_apply, Matrix.transpose_apply, hW_eq, sq, nw]
    ext k₁ k₂
    have hmid : ((2 : ℝ) • (Matrix.diagonal (st t).1 * ((st t).2 * (st t).2ᵀ) * Matrix.diagonal (st t).1) -
        (1 / (m : ℝ)) • (((st t).2 * (st t).2ᵀ) * ((st t).2 * (st t).2ᵀ))) =
        Matrix.of (fun _ _ => -Real.exp (-2 * lam * t) * c₀ * nw) := by
      ext j₁ j₂; rw [hG]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.of_apply, ha_eq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_eq_single j₂]
      · simp only [↓reduceIte]; rw [Finset.sum_eq_single j₁]
        · simp only [↓reduceIte]
          have h2a : 2 * α ^ 2 - nw = -Real.exp (-2 * lam * t) * c₀ := by
            unfold degImb at himb; push_cast at himb; linarith
          have hm1 : 1 / (m : ℝ) * ((m : ℝ) * (nw * nw)) = nw * nw := by field_simp [hmp]
          rw [hm1]
          calc 2 * (α * nw * α) - nw * nw
              = (2 * α ^ 2 - nw) * nw := by ring
            _ = -Real.exp (-2 * lam * t) * c₀ * nw := by rw [h2a]
        · intro j' _ hne; simp [Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ j₁)).elim
      · intro j' _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ j₂)).elim
    have hrew : (2 : ℝ) • ((st t).2ᵀ * (Matrix.diagonal (st t).1 * ((st t).2 * (st t).2ᵀ) *
          Matrix.diagonal (st t).1) * (st t).2) -
        (1 / (m : ℝ)) • ((st t).2ᵀ * (((st t).2 * (st t).2ᵀ) * ((st t).2 * (st t).2ᵀ)) * (st t).2) =
        (st t).2ᵀ * ((2 : ℝ) • (Matrix.diagonal (st t).1 * ((st t).2 * (st t).2ᵀ) *
          Matrix.diagonal (st t).1) - (1 / (m : ℝ)) • (((st t).2 * (st t).2ᵀ) * ((st t).2 * (st t).2ᵀ))) *
          (st t).2 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hrew, hmid]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, hW_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hfrob_outer : frobNorm (Matrix.of fun k₁ k₂ : Fin d => w k₁ * w k₂) = nw := by
    have hsq : frobNorm (Matrix.of fun k₁ k₂ : Fin d => w k₁ * w k₂) ^ 2 = nw ^ 2 := by
      rw [frobNorm_sq_eq_sum]; dsimp only [nw]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k₂ _ => by simp only [Matrix.of_apply]; ring
    have hs := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hs
  have hfrob_W : frobNorm (st t).2 ^ 2 = (m : ℝ) * nw := by
    rw [frobNorm_sq_eq_sum]; simp [hW_eq, nw, Finset.sum_const, nsmul_eq_mul]
  have hsmul : ∀ (s : ℝ) (A : Matrix (Fin d) (Fin d) ℝ), frobNorm (s • A) = |s| * frobNorm A := by
    intro s A
    have hsq : frobNorm (s • A) ^ 2 = (|s| * frobNorm A) ^ 2 := by
      rw [frobNorm_sq_eq_sum, mul_pow, sq_abs, frobNorm_sq_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
          simp [Matrix.smul_apply, smul_eq_mul]; ring
    have hs := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (mul_nonneg (abs_nonneg _) (frobNorm_nonneg _))] at hs
  rw [hdiff, hsmul, hfrob_outer]
  have hnw_nn : 0 ≤ nw := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (sq_nonneg (m : ℝ)), abs_of_nonneg hnw_nn]
  have hW4 : (m : ℝ) ^ 2 * nw ^ 2 ≤ (2 * E₀ / lam) ^ 2 := by
    calc (m : ℝ) ^ 2 * nw ^ 2 = ((m : ℝ) * nw) ^ 2 := by ring
      _ = (frobNorm (st t).2 ^ 2) ^ 2 := by rw [hfrob_W]
      _ ≤ (2 * E₀ / lam) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hW_bd 2
  calc Real.exp (-2 * lam * t) * |c₀| * (m : ℝ) ^ 2 * nw * nw
      = Real.exp (-2 * lam * t) * ((m : ℝ) ^ 2 * nw ^ 2) * |c₀| := by ring
    _ ≤ Real.exp (-2 * lam * t) * (2 * E₀ / lam) ^ 2 * |c₀| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW4 (Real.exp_pos _).le) (abs_nonneg _)

/-! ### 7. Concrete `m = 2, d = 2, N = 2` Witness -/

/-- Packages (1) unconditional unbalanced aligned `e^{-2t}` NFA decay (`C₀ = 7`),
(2) whitened balanced orthogonality-breaking counterexample (`-8 < 0`), and
(3) `m = 2` shared-axis `2 AGOP = (1/2) M₁³ ≠ M₁³` separation. -/
theorem m55_quad_dynamic_nfa_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let y1 : Fin 2 → ℝ := ![1, 2]
    let st1 : QuadState 2 2 := (![2, 0], ![![1, 0], ![0, 2]])
    let E1 := regMSE (powAct 2) 1 X y1 st1.1 st1.2
    (∃ st : ℝ → QuadState 2 2,
      st 0 = st1 ∧
      (∀ t ≥ 0, HasDerivWithinAt st (quadField 1 X y1 (st t)) (Ici 0) t) ∧
      (∀ t ≥ 0, ∀ j₁ j₂ : Fin 2, j₁ ≠ j₂ → ((st t).2 * ((st t).2)ᵀ) j₁ j₂ = 0) ∧
      (∀ t ≥ 0,
        frobNorm ((2 : ℝ) • nlAGOP (powAct 2) (st t).1 (st t).2 X -
          featGram (st t).2 * featGram (st t).2 * featGram (st t).2) ≤
        Real.exp (-2 * t) * (2 * E1) ^ 2 * 7)) ∧
    (∃ st : ℝ → QuadState 2 2,
      HasDerivWithinAt (fun s => ((st s).2 * ((st s).2)ᵀ) 0 1) (-8) (Ici 0) 0 ∧
      ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, ((st t).2 * ((st t).2)ᵀ) 0 1 < 0) ∧
    (let a2 : Fin 2 → ℝ := fun _ => 1 / Real.sqrt 2
     let W2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ k => ![1, 0] k
     (2 : ℝ) • nlAGOP (powAct 2) a2 W2 X =
       (1 / 2 : ℝ) • (featGram W2 * featGram W2 * featGram W2) ∧
     (2 : ℝ) • nlAGOP (powAct 2) a2 W2 X ≠
       featGram W2 * featGram W2 * featGram W2) := by
  intro X y1 st1 E1
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hwhite : (2 : ℝ)⁻¹ • (X * Xᵀ) = 1 := by
    simp only [X, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one,
      smul_smul]
    rw [show (2 : ℝ)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) = 1 by nlinarith [hsq2], one_smul]
  refine ⟨?_, ?_, ?_⟩
  · have hX : IsFrameAligned X (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨⟨by simp, by simp⟩, fun α => ⟨α, fun k hk => by simp [X, Matrix.one_apply_ne hk]⟩⟩
    have hrow : IsRowFrameAligned st1.2 (1 : Matrix (Fin 2) (Fin 2) ℝ) id :=
      ⟨Function.injective_id, fun j k hk => by
        fin_cases j <;> fin_cases k <;> simp_all [st1]⟩
    have hC0 : ∀ j : Fin 2, |degImb 2 st1.1 st1.2 j| ≤ 7 := fun j => by
      fin_cases j <;> simp [degImb, st1, Fin.sum_univ_two] <;> norm_num
    obtain ⟨st, h0, hd, _, horth, hdec, _⟩ :=
      quad_aligned_uncond_nfa_decay (lam := 1) (C0 := 7) zero_lt_one hX hwhite y1 hrow
        (by norm_num) hC0
    exact ⟨st, h0, hd, horth, fun t ht => by simpa [E1] using hdec t ht⟩
  · obtain ⟨_, _, _, st, _, _, hGd, hneg⟩ := quad_orth_not_invariant_counterexample zero_lt_one
    exact ⟨st, hGd, hneg⟩
  · intro a2 W2
    have hbal : (∑ k : Fin 2, (![1, 0] : Fin 2 → ℝ) k ^ 2) = 2 * (1 / Real.sqrt 2) ^ 2 := by
      simp [Fin.sum_univ_two, hsq2]
    have hlaw := quad_dup_axis_nfa_law (m := 2) (by decide) (1 / Real.sqrt 2) ![1, 0] X hwhite hbal
    refine ⟨by simpa [a2, W2] using hlaw, fun heq => ?_⟩
    have h00 := congr_fun (congr_fun (hlaw.symm.trans heq) 0) 0
    have hM3_00 : (featGram W2 * featGram W2 * featGram W2) 0 0 = 8 := by
      simp [featGram, W2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; norm_num
    change (1 / (2 : ℝ)) * (featGram W2 * featGram W2 * featGram W2) 0 0 =
      (featGram W2 * featGram W2 * featGram W2) 0 0 at h00
    rw [hM3_00] at h00
    norm_num at h00

end TheoryLab.NNSubRiemannian.M55QuadNetDynamicNFA

