import TheoryLab.NNSubRiemannian.D40PotentialHedgeReplicatorAndOMWU
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# M48 (`M-14` | NEW Level-2 Frontier: Martingales, Ville/E-Values & Sharp Concentration)

Opens brand-new Level-2 frontier **`M-14`** (finite-probability-space martingales, optional
stopping, anytime-valid `e`-processes, Azuma–Hoeffding, Bernstein/Freedman, McDiarmid bounded
differences, and Wald's identities — **223rd Lean file**, directly closing `M-10`'s McDiarmid gap
and cross-bridging `D40.hoeffding_cgf_le`!):

1. **Discrete Filtrations, Tower Law, Optional Stopping, Ville & Doob's `L²` Maximal Inequality
   (`martingale_optional_stopping_ville_and_doob`)**:
   - General partition filtration `tag : ℕ → Ω → α` on any `[Fintype Ω] [DecidableEq Ω]` with
     `p : Ω → ℝ` on the simplex (allowing zero-probability atoms!).
   - Unconditional tower law `𝔼[Y · X] = 𝔼[Y · condExp_t X]` for any `ℱ_t`-adapted `Y`.
   - **Doob's Optional Stopping Theorem** for bounded stopping times `τ ≤ T`:
     supermartingale `𝔼[S_τ] ≤ 𝔼[S_0]`, martingale `𝔼[M_τ] = 𝔼[M_0]`, submartingale `𝔼[S_0] ≤ 𝔼[S_τ]`.
   - **Ville's Maximal Supermartingale Inequality** (`e`-values / anytime-valid inference):
     for any nonnegative supermartingale `E_t ≥ 0` with `E_0 ≡ 1` and `α ∈ (0, 1)`,
     `P(∃ t ≤ T, E_t ≥ 1 / α) ≤ α`!
   - **Doob's Maximal Submartingale Inequality** `c · P(∃ t ≤ T, c ≤ S_t) ≤ 𝔼[1_{A} · S_T] ≤ 𝔼[max 0 S_T]`,
     and exact **Doob's `L²` Maximal Inequality** `𝔼[(max_{t ≤ T} S_t)²] ≤ 4 𝔼[S_T²]` for nonnegative
     submartingales (pure finite layer-cake + Cauchy–Schwarz proof!).

2. **Azuma–Hoeffding (via `D40.hoeffding_cgf_le`), Bernstein / Freedman & McDiarmid
   (`azuma_bernstein_and_mcdiarmid`)**:
   - Exact **Azuma–Hoeffding inequality** with `ℱ_t`-adapted difference intervals `[a_t(ω), b_t(ω)]`
     of width `≤ c_t`: `P(M_T - M_0 ≥ ε) ≤ exp(-2 ε² / ∑_{t < T} c_t²)`, plus two-sided bound.
   - Elementary **Bernstein MGF inequality**: `exp x ≤ 1 + x + x² / (2 (1 - x/3))` for ALL `x < 3`
     (both positive & negative `x`!).
   - Exact **Freedman / Bernstein martingale inequality** for zero-mean differences `d_t ≤ M` with
     predictable variance `condExp_t(d_t²) ≤ v_t`, `∑_{t < T} v_t ≤ V`:
     `P(M_T - M_0 ≥ ε) ≤ exp(-ε² / (2 (V + M ε / 3)))`!
   - Exact **McDiarmid's Bounded-Differences Inequality** on finite product spaces `Fin n → A`
     (closing `M-10`'s gap via the exact Doob exposure martingale + adapted Azuma–Hoeffding!).

3. **Wald's First & Second Identities & Kelly Log-Optimal `e`-Process
   (`wald_identities_and_kelly_evalue`)**:
   - Exact **Wald's First Identity** `𝔼[S_τ] = μ 𝔼[τ]` and **Wald's Second Identity**
     `𝔼[(S_τ - μ τ)²] = σ² 𝔼[τ]` for bounded stopping times `τ ≤ T`!
   - Exact **Kelly log-optimal betting `e`-value** on Bernoulli(`p`) (`1/2 < p < 1`):
     null martingale `𝔼_{1/2}[1 + λ R] = 1` for ALL `λ ∈ [-1, 1]`, and unique maximizer
     `λ* = 2p - 1` of `𝔼_p[log(1 + λ R)]` with exact growth rate `D_KL(p ‖ 1/2) > 0`!

4. **Concrete Witnesses (`martingale_concentration_m48_witness`)**:
   - 2-step fair-coin doubling martingale (`1 → {2, 0} → {4, 0}`): exact Ville tightness
     `P(max_{t ≤ 2} M_t ≥ 2) = 1/2` vs. fixed-`T = 2` `P(M_2 ≥ 2) = 1/4` (`2×` p-hacking gap),
     and Doob `L²` check `11/2 ≤ 16`.
   - Asymmetric Bernstein vs. Hoeffding (`p = 1/100, T = 100, ε = 5`): exponent `75/16 > 9 · (1/2)`.
   - Kelly `e`-process at `p = 3/4`: `λ* = 1/2`, growth rate `3/4 log(3/2) + 1/4 log(1/2) > 0`.
-/

open scoped BigOperators
open Filter Topology

namespace TheoryLab.NNSubRiemannian.M48

open TheoryLab.NNSubRiemannian.D40 (IsSimplex mwuZ hoeffding_cgf_le)

/-! ### 1. Finite Partition Filtrations, Tower Law, Optional Stopping, Ville & Doob `L²` -/

/-- Expectation under finite probability weights `p : Ω → ℝ`. -/
noncomputable def fExp {Ω : Type*} [Fintype Ω] (p X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, p ω * X ω

/-- Event probability under `p`. -/
noncomputable def fProb {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (P : Ω → Prop) : ℝ :=
  letI := Classical.decPred P
  ∑ ω : Ω, if P ω then p ω else 0

/-- Atom fiber of `ω` at time `t` under partition tag `tag`. -/
noncomputable def fiber {Ω α : Type*} [Fintype Ω] (tag : ℕ → Ω → α) (t : ℕ) (ω : Ω) : Finset Ω :=
  letI := Classical.decEq α
  Finset.univ.filter fun ω' => tag t ω' = tag t ω

private lemma mem_fiber_iff {Ω α : Type*} [Fintype Ω] {tag : ℕ → Ω → α} {t : ℕ} {ω ω' : Ω} :
    ω' ∈ fiber tag t ω ↔ tag t ω' = tag t ω := by
  unfold fiber
  simp

/-- Conditional expectation `𝔼[X | ℱ_t]` on finite partition filtration `tag`. -/
noncomputable def condExp {Ω α : Type*} [Fintype Ω] (p : Ω → ℝ) (tag : ℕ → Ω → α)
    (t : ℕ) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ ω' ∈ fiber tag t ω, p ω' * X ω') / (∑ ω' ∈ fiber tag t ω, p ω')

/-- Measurability w.r.t. the partition at time `t`. -/
def Adapted {Ω α : Type*} (tag : ℕ → Ω → α) (t : ℕ) (X : Ω → ℝ) : Prop :=
  ∀ ω₁ ω₂ : Ω, tag t ω₁ = tag t ω₂ → X ω₁ = X ω₂

/-- Filtration refinement: knowledge at `t + 1` determines knowledge at `t`. -/
def Refines {Ω α : Type*} (tag : ℕ → Ω → α) : Prop :=
  ∀ t ω₁ ω₂, tag (t + 1) ω₁ = tag (t + 1) ω₂ → tag t ω₁ = tag t ω₂

lemma refines_le {Ω α : Type*} {tag : ℕ → Ω → α} (href : Refines tag)
    {s t : ℕ} (hst : s ≤ t) {ω₁ ω₂ : Ω} (h : tag t ω₁ = tag t ω₂) :
    tag s ω₁ = tag s ω₂ := by
  induction t with
  | zero =>
    have : s = 0 := Nat.eq_zero_of_le_zero hst
    subst this; exact h
  | succ k ih =>
    by_cases hsk : s = k + 1
    · subst hsk; exact h
    · exact ih (by omega) (href k ω₁ ω₂ h)

lemma adapted_of_le {Ω α : Type*} {tag : ℕ → Ω → α} (href : Refines tag)
    {s t : ℕ} (hst : s ≤ t) {X : Ω → ℝ} (had : Adapted tag s X) :
    Adapted tag t X :=
  fun ω₁ ω₂ h => had ω₁ ω₂ (refines_le href hst h)

/-- Discrete martingale up to horizon `T`. -/
def IsMartingale {Ω α : Type*} [Fintype Ω] (p : Ω → ℝ) (tag : ℕ → Ω → α) (T : ℕ)
    (M : ℕ → Ω → ℝ) : Prop :=
  (∀ t ≤ T, Adapted tag t (M t)) ∧
  (∀ t < T, ∀ ω, condExp p tag t (M (t + 1)) ω = M t ω)

/-- Discrete supermartingale up to horizon `T`. -/
def IsSupermartingale {Ω α : Type*} [Fintype Ω] (p : Ω → ℝ) (tag : ℕ → Ω → α) (T : ℕ)
    (S : ℕ → Ω → ℝ) : Prop :=
  (∀ t ≤ T, Adapted tag t (S t)) ∧
  (∀ t < T, ∀ ω, condExp p tag t (S (t + 1)) ω ≤ S t ω)

/-- Discrete submartingale up to horizon `T`. -/
def IsSubmartingale {Ω α : Type*} [Fintype Ω] (p : Ω → ℝ) (tag : ℕ → Ω → α) (T : ℕ)
    (S : ℕ → Ω → ℝ) : Prop :=
  (∀ t ≤ T, Adapted tag t (S t)) ∧
  (∀ t < T, ∀ ω, S t ω ≤ condExp p tag t (S (t + 1)) ω)

/-- Bounded stopping time `τ ≤ T` adapted to `tag`. -/
def IsStoppingTime {Ω α : Type*} (tag : ℕ → Ω → α) (T : ℕ) (τ : Ω → ℕ) : Prop :=
  (∀ ω, τ ω ≤ T) ∧
  (∀ t ≤ T, ∀ ω₁ ω₂, tag t ω₁ = tag t ω₂ → (τ ω₁ ≤ t ↔ τ ω₂ ≤ t))

/-- Fiber invariance of `condExp`. -/
lemma condExp_adapted {Ω α : Type*} [Fintype Ω] (p : Ω → ℝ) (tag : ℕ → Ω → α)
    (t : ℕ) (X : Ω → ℝ) : Adapted tag t (condExp p tag t X) := by
  intro ω₁ ω₂ h
  have hfib : fiber tag t ω₁ = fiber tag t ω₂ := by
    classical
    ext ω'; simp [fiber, h]
  simp only [condExp, hfib]

/-- Unconditional tower law: `𝔼[Y · X] = 𝔼[Y · condExp_t X]` for ANY `p ≥ 0` (even with zero atoms!)
and ANY `ℱ_t`-adapted `Y`. -/
lemma tower_mul {Ω α : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (tag : ℕ → Ω → α) (t : ℕ) {Y : Ω → ℝ} (hY : Adapted tag t Y) (X : Ω → ℝ) :
    fExp p (fun ω => Y ω * X ω) = fExp p (fun ω => Y ω * condExp p tag t X ω) := by
  classical
  unfold fExp
  let keys : Finset α := Finset.univ.image (tag t)
  have hL : ∑ ω : Ω, p ω * (Y ω * X ω) =
      ∑ k ∈ keys, ∑ ω ∈ Finset.univ.filter (fun ω' => tag t ω' = k), p ω * (Y ω * X ω) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω)) _
  have hR : ∑ ω : Ω, p ω * (Y ω * condExp p tag t X ω) =
      ∑ k ∈ keys, ∑ ω ∈ Finset.univ.filter (fun ω' => tag t ω' = k),
        p ω * (Y ω * condExp p tag t X ω) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω)) _
  rw [hL, hR]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨ω₀, _, hω₀⟩ := Finset.mem_image.mp hk
  set F := Finset.univ.filter (fun ω' => tag t ω' = k)
  have hF_eq : ∀ ω ∈ F, fiber tag t ω = F := by
    intro ω hω
    have htag : tag t ω = k := (Finset.mem_filter.mp hω).2
    ext ω'; simp only [fiber, F, Finset.mem_filter, Finset.mem_univ, true_and, htag]
  have hY_eq : ∀ ω ∈ F, Y ω = Y ω₀ := fun ω hω =>
    hY ω ω₀ (by rw [(Finset.mem_filter.mp hω).2, hω₀])
  have hC_eq : ∀ ω ∈ F, condExp p tag t X ω = (∑ ω' ∈ F, p ω' * X ω') / (∑ ω' ∈ F, p ω') := by
    intro ω hω
    simp only [condExp, hF_eq ω hω]
  have hSL : ∑ ω ∈ F, p ω * (Y ω * X ω) = Y ω₀ * ∑ ω ∈ F, p ω * X ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => by rw [hY_eq ω hω]; ring
  have hSR : ∑ ω ∈ F, p ω * (Y ω * condExp p tag t X ω) =
      Y ω₀ * ((∑ ω ∈ F, p ω) * ((∑ ω' ∈ F, p ω' * X ω') / (∑ ω' ∈ F, p ω'))) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => by rw [hY_eq ω hω, hC_eq ω hω]; ring
  rw [hSL, hSR]
  set Psum := ∑ ω ∈ F, p ω
  by_cases hP : Psum = 0
  · have hall : ∀ ω ∈ F, p ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => hp ω).mp hP
    have hX0 : ∑ ω ∈ F, p ω * X ω = 0 :=
      Finset.sum_eq_zero fun ω hω => by rw [hall ω hω, zero_mul]
    rw [hX0, hP]; ring
  · rw [mul_div_cancel₀ _ hP]

/-- Unconditional tower law for expectation: `𝔼[condExp_t X] = 𝔼[X]`. -/
lemma tower_exp {Ω α : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (tag : ℕ → Ω → α) (t : ℕ) (X : Ω → ℝ) :
    fExp p (condExp p tag t X) = fExp p X := by
  have h := tower_mul hp tag t (Y := fun _ => 1) (fun _ _ _ => rfl) X
  simpa using h.symm

/-- Conditional expectation preserves pointwise upper bounds (on `p ≥ 0`). -/
lemma condExp_mono {Ω α : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (tag : ℕ → Ω → α) (t : ℕ) {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) (ω : Ω) :
    condExp p tag t X ω ≤ condExp p tag t Y ω := by
  unfold condExp
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun ω' _ => hp ω')
  exact Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (h ω') (hp ω')

/-- Conditional expectation of an adapted function returns itself on positive-probability atoms. -/
lemma condExp_of_adapted {Ω α : Type*} [Fintype Ω] {p : Ω → ℝ}
    (tag : ℕ → Ω → α) (t : ℕ) {X : Ω → ℝ} (hX : Adapted tag t X) (ω : Ω)
    (hpos : ∑ ω' ∈ fiber tag t ω, p ω' ≠ 0) :
    condExp p tag t X ω = X ω := by
  unfold condExp
  have hnum : ∑ ω' ∈ fiber tag t ω, p ω' * X ω' = (∑ ω' ∈ fiber tag t ω, p ω') * X ω := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω' hω' => ?_
    classical
    rw [hX ω' ω (Finset.mem_filter.mp hω').2]
  rw [hnum, mul_div_cancel_left₀ _ hpos]

/-- Telescoping representation of a stopped process:
`S (τ ω) ω - S 0 ω = ∑ t ∈ range T, 1_{t < τ ω} (S (t+1) ω - S t ω)`. -/
lemma stopped_telescope {Ω : Type*} (S : ℕ → Ω → ℝ) (T : ℕ) (τ : Ω → ℕ)
    (hbd : ∀ ω, τ ω ≤ T) (ω : Ω) :
    S (τ ω) ω - S 0 ω = ∑ t ∈ Finset.range T, if t < τ ω then S (t + 1) ω - S t ω else 0 := by
  have h1 : ∑ t ∈ Finset.range T, (if t < τ ω then S (t + 1) ω - S t ω else 0) =
      ∑ t ∈ Finset.range (τ ω), (S (t + 1) ω - S t ω) := by
    rw [← Finset.sum_filter]
    congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    have := hbd ω; omega
  rw [h1, Finset.sum_range_sub (fun t => S t ω) (τ ω)]

/-- First-hitting stopping time `τ(ω) = min {t ≤ T | c ≤ S t ω}` (or `T` if never hit). -/
noncomputable def hitTime {Ω : Type*} (S : ℕ → Ω → ℝ) (T : ℕ) (c : ℝ) (ω : Ω) : ℕ :=
  letI := Classical.decPred fun t => t ≤ T ∧ c ≤ S t ω
  if h : ∃ t, t ≤ T ∧ c ≤ S t ω then Nat.find h else T

private lemma hitTime_le_T {Ω : Type*} (S : ℕ → Ω → ℝ) (T : ℕ) (c : ℝ) (ω : Ω) :
    hitTime S T c ω ≤ T := by
  letI := Classical.decPred fun t => t ≤ T ∧ c ≤ S t ω
  unfold hitTime
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_refl T

private lemma hitTime_spec {Ω : Type*} (S : ℕ → Ω → ℝ) (T : ℕ) (c : ℝ) (ω : Ω)
    (h : ∃ t ≤ T, c ≤ S t ω) : c ≤ S (hitTime S T c ω) ω := by
  letI := Classical.decPred fun t => t ≤ T ∧ c ≤ S t ω
  have h' : ∃ t, t ≤ T ∧ c ≤ S t ω := h
  unfold hitTime
  rw [dif_pos h']
  exact (Nat.find_spec h').2

private lemma hitTime_eq_T_of_not {Ω : Type*} (S : ℕ → Ω → ℝ) (T : ℕ) (c : ℝ) (ω : Ω)
    (h : ¬ ∃ t ≤ T, c ≤ S t ω) : hitTime S T c ω = T := by
  letI := Classical.decPred fun t => t ≤ T ∧ c ≤ S t ω
  have h' : ¬ ∃ t, t ≤ T ∧ c ≤ S t ω := h
  unfold hitTime
  rw [dif_neg h']

private lemma hitTime_le_iff {Ω : Type*} (S : ℕ → Ω → ℝ) {T t : ℕ} (ht : t < T) (c : ℝ) (ω : Ω) :
    hitTime S T c ω ≤ t ↔ ∃ s ≤ t, c ≤ S s ω := by
  letI := Classical.decPred fun k => k ≤ T ∧ c ≤ S k ω
  unfold hitTime
  split_ifs with h
  · exact ⟨fun hle => ⟨Nat.find h, hle, (Nat.find_spec h).2⟩,
      fun ⟨s, hst, hs⟩ => le_trans (Nat.find_min' h ⟨le_trans hst (le_of_lt ht), hs⟩) hst⟩
  · exact ⟨fun hle => absurd hle (not_le_of_gt ht),
      fun ⟨s, hst, hs⟩ => (h ⟨s, le_trans hst (le_of_lt ht), hs⟩).elim⟩

lemma hitTime_isStoppingTime {Ω α : Type*} {tag : ℕ → Ω → α} {T : ℕ}
    (href : Refines tag) {S : ℕ → Ω → ℝ} (had : ∀ t ≤ T, Adapted tag t (S t)) (c : ℝ) :
    IsStoppingTime tag T (hitTime S T c) := by
  refine ⟨hitTime_le_T S T c, ?_⟩
  intro t ht ω₁ ω₂ htag
  by_cases htT : t = T
  · subst htT
    exact ⟨fun _ => hitTime_le_T S t c ω₂, fun _ => hitTime_le_T S t c ω₁⟩
  · have htlt : t < T := lt_of_le_of_ne ht htT
    rw [hitTime_le_iff S htlt c ω₁, hitTime_le_iff S htlt c ω₂]
    constructor
    · rintro ⟨s, hst, hs⟩
      exact ⟨s, hst, by rwa [← had s (le_trans hst ht) ω₁ ω₂ (refines_le href hst htag)]⟩
    · rintro ⟨s, hst, hs⟩
      exact ⟨s, hst, by rwa [had s (le_trans hst ht) ω₁ ω₂ (refines_le href hst htag)]⟩

/-- **Theorem 1 (`martingale_optional_stopping_ville_and_doob`)**:
1. Exact **Doob's Optional Stopping** for supermartingales (`𝔼[S_τ] ≤ 𝔼[S_0]`), martingales
   (`𝔼[M_τ] = 𝔼[M_0]`), and submartingales (`𝔼[S_0] ≤ 𝔼[S_τ]`).
2. **Ville's Maximal Supermartingale Inequality** (`e`-values / anytime-valid testing):
   `E_t ≥ 0`, `E_0 ≡ 1`, `α ∈ (0, 1)` ⇒ `P(∃ t ≤ T, 1/α ≤ E_t) ≤ α`.
3. **Doob's Maximal Submartingale Inequality**:
   `c · P(∃ t ≤ T, c ≤ S_t) ≤ ∑_{A} p ω * S_T ω ≤ 𝔼[max 0 S_T]`.
4. **Doob's `L²` Maximal Inequality** for nonnegative submartingales:
   `𝔼[(max_{t ≤ T} S_t)²] ≤ 4 𝔼[S_T²]`! -/
theorem martingale_optional_stopping_ville_and_doob {Ω α : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {tag : ℕ → Ω → α} {T : ℕ} (href : Refines tag) :
    (∀ (S : ℕ → Ω → ℝ) (τ : Ω → ℕ),
      IsSupermartingale p tag T S → IsStoppingTime tag T τ → fExp p (fun ω => S (τ ω) ω) ≤ fExp p (S 0)) ∧
    (∀ (M : ℕ → Ω → ℝ) (τ : Ω → ℕ),
      IsMartingale p tag T M → IsStoppingTime tag T τ → fExp p (fun ω => M (τ ω) ω) = fExp p (M 0)) ∧
    (∀ (S : ℕ → Ω → ℝ) (τ : Ω → ℕ),
      IsSubmartingale p tag T S → IsStoppingTime tag T τ → fExp p (S 0) ≤ fExp p (fun ω => S (τ ω) ω)) ∧
    (∀ (E : ℕ → Ω → ℝ) (a : ℝ),
      IsSupermartingale p tag T E →
      (∀ t ≤ T, ∀ ω, 0 ≤ E t ω) →
      (∀ ω, E 0 ω = 1) →
      (∑ ω : Ω, p ω = 1) →
      0 < a →
      fProb p (fun ω => ∃ t ≤ T, 1 / a ≤ E t ω) ≤ a) ∧
    (∀ (S : ℕ → Ω → ℝ) (c : ℝ),
      IsSubmartingale p tag T S →
      0 < c →
      letI := Classical.decPred fun ω => ∃ t ≤ T, c ≤ S t ω
      c * fProb p (fun ω => ∃ t ≤ T, c ≤ S t ω) ≤
        ∑ ω : Ω, (if ∃ t ≤ T, c ≤ S t ω then p ω * S T ω else 0) ∧
      c * fProb p (fun ω => ∃ t ≤ T, c ≤ S t ω) ≤ fExp p (fun ω => max 0 (S T ω))) ∧
    (∀ (S : ℕ → Ω → ℝ),
      IsSubmartingale p tag T S →
      (∀ t ≤ T, ∀ ω, 0 ≤ S t ω) →
      let Mstar : Ω → ℝ := fun ω => (Finset.range (T + 1)).sup' (by simp) (fun t => S t ω)
      fExp p (fun ω => (Mstar ω) ^ 2) ≤ 4 * fExp p (fun ω => (S T ω) ^ 2)) := by
  have hstep_exp : ∀ (X : ℕ → Ω → ℝ) (τ : Ω → ℕ),
      IsStoppingTime tag T τ →
      fExp p (fun ω => X (τ ω) ω) - fExp p (X 0) =
        ∑ t ∈ Finset.range T,
          fExp p (fun ω => (if t < τ ω then (1 : ℝ) else 0) * (condExp p tag t (X (t + 1)) ω - X t ω)) := by
    intro X τ ⟨hbd, hadτ⟩
    have hdiff : fExp p (fun ω => X (τ ω) ω) - fExp p (X 0) =
        ∑ t ∈ Finset.range T, fExp p (fun ω => (if t < τ ω then (1 : ℝ) else 0) * (X (t + 1) ω - X t ω)) := by
      unfold fExp
      rw [← Finset.sum_sub_distrib]
      calc ∑ ω : Ω, (p ω * X (τ ω) ω - p ω * X 0 ω)
          = ∑ ω : Ω, p ω * ∑ t ∈ Finset.range T,
              (if t < τ ω then (1 : ℝ) else 0) * (X (t + 1) ω - X t ω) := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [← mul_sub, stopped_telescope X T τ hbd ω]
              congr 1; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
        _ = ∑ t ∈ Finset.range T, ∑ ω : Ω,
              p ω * ((if t < τ ω then (1 : ℝ) else 0) * (X (t + 1) ω - X t ω)) := by
              simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hdiff]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htT : t ≤ T := le_of_lt (Finset.mem_range.mp ht)
    have hYad : Adapted tag t (fun ω => if t < τ ω then (1 : ℝ) else 0) := by
      intro ω₁ ω₂ htag
      have hiff := hadτ t htT ω₁ ω₂ htag
      have : t < τ ω₁ ↔ t < τ ω₂ := by omega
      simp [this]
    have htower := tower_mul hp tag t hYad (X (t + 1))
    unfold fExp at htower ⊢
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hsuper : ∀ (S : ℕ → Ω → ℝ) (τ : Ω → ℕ),
      IsSupermartingale p tag T S → IsStoppingTime tag T τ →
      fExp p (fun ω => S (τ ω) ω) ≤ fExp p (S 0) := by
    intro S τ ⟨_, hle⟩ hτ
    have h := hstep_exp S τ hτ
    have hnonpos : ∑ t ∈ Finset.range T,
        fExp p (fun ω => (if t < τ ω then (1 : ℝ) else 0) * (condExp p tag t (S (t + 1)) ω - S t ω)) ≤ 0 :=
      Finset.sum_nonpos fun t ht =>
        Finset.sum_nonpos fun ω _ => mul_nonpos_of_nonneg_of_nonpos (hp ω)
          (mul_nonpos_of_nonneg_of_nonpos (by split_ifs <;> norm_num)
            (by linarith [hle t (Finset.mem_range.mp ht) ω]))
    linarith
  have hsub : ∀ (S : ℕ → Ω → ℝ) (τ : Ω → ℕ),
      IsSubmartingale p tag T S → IsStoppingTime tag T τ →
      fExp p (S 0) ≤ fExp p (fun ω => S (τ ω) ω) := by
    intro S τ ⟨_, hge⟩ hτ
    have h := hstep_exp S τ hτ
    have hnonneg : 0 ≤ ∑ t ∈ Finset.range T,
        fExp p (fun ω => (if t < τ ω then (1 : ℝ) else 0) * (condExp p tag t (S (t + 1)) ω - S t ω)) :=
      Finset.sum_nonneg fun t ht =>
        Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω)
          (mul_nonneg (by split_ifs <;> norm_num)
            (by linarith [hge t (Finset.mem_range.mp ht) ω]))
    linarith
  have hdoob : ∀ (S : ℕ → Ω → ℝ) (c : ℝ),
      IsSubmartingale p tag T S →
      0 < c →
      letI := Classical.decPred fun ω => ∃ t ≤ T, c ≤ S t ω
      c * fProb p (fun ω => ∃ t ≤ T, c ≤ S t ω) ≤
        ∑ ω : Ω, (if ∃ t ≤ T, c ≤ S t ω then p ω * S T ω else 0) := by
    intro S c hS _
    classical
    let τ := hitTime S T c
    have hτ : IsStoppingTime tag T τ := hitTime_isStoppingTime href hS.1 c
    have hτT := hsub (fun t ω => S t ω) τ hS hτ
    -- Better: apply optional stopping to the shifted submartingale `S' t = S t`?
    -- Wait: we need `𝔼[S_τ] ≤ 𝔼[S_T]`! Apply `hsub` to `t ↦ S (T - ...)`: no, use `hstep_exp` on `[τ, T]`!
    have htail : fExp p (fun ω => S (τ ω) ω) ≤ fExp p (S T) := by
      have hdiff : fExp p (S T) - fExp p (fun ω => S (τ ω) ω) =
          ∑ t ∈ Finset.range T,
            fExp p (fun ω => (if τ ω ≤ t then (1 : ℝ) else 0) * (condExp p tag t (S (t + 1)) ω - S t ω)) := by
        have htel : ∀ ω, S T ω - S (τ ω) ω =
            ∑ t ∈ Finset.range T, (if τ ω ≤ t then (1 : ℝ) else 0) * (S (t + 1) ω - S t ω) := by
          intro ω
          have h1 := stopped_telescope S T (fun _ => T) (fun _ => le_refl T) ω
          have h2 := stopped_telescope S T τ hτ.1 ω
          have hsum : S T ω - S (τ ω) ω =
              ∑ t ∈ Finset.range T,
                ((if t < T then S (t + 1) ω - S t ω else 0) -
                 (if t < τ ω then S (t + 1) ω - S t ω else 0)) := by
            rw [Finset.sum_sub_distrib]; linarith
          rw [hsum]
          refine Finset.sum_congr rfl fun t ht => ?_
          have htlt : t < T := Finset.mem_range.mp ht
          by_cases h : τ ω ≤ t
          · simp [htlt, h, not_lt_of_ge h]
          · simp [htlt, h, lt_of_not_ge h]
        have hrew : fExp p (S T) - fExp p (fun ω => S (τ ω) ω) =
            ∑ t ∈ Finset.range T,
              fExp p (fun ω => (if τ ω ≤ t then (1 : ℝ) else 0) * (S (t + 1) ω - S t ω)) := by
          unfold fExp
          rw [← Finset.sum_sub_distrib]
          calc ∑ ω : Ω, (p ω * S T ω - p ω * S (τ ω) ω)
              = ∑ ω : Ω, p ω * ∑ t ∈ Finset.range T,
                  (if τ ω ≤ t then (1 : ℝ) else 0) * (S (t + 1) ω - S t ω) :=
                  Finset.sum_congr rfl fun ω _ => by rw [← mul_sub, htel ω]
            _ = ∑ t ∈ Finset.range T, ∑ ω : Ω,
                  p ω * ((if τ ω ≤ t then (1 : ℝ) else 0) * (S (t + 1) ω - S t ω)) := by
                  simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        rw [hrew]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hYad : Adapted tag t (fun ω => if τ ω ≤ t then (1 : ℝ) else 0) := by
          intro ω₁ ω₂ htag
          simp [hτ.2 t (le_of_lt (Finset.mem_range.mp ht)) ω₁ ω₂ htag]
        have htower := tower_mul hp tag t hYad (S (t + 1))
        unfold fExp at htower ⊢
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        linarith
      have hnn : 0 ≤ ∑ t ∈ Finset.range T,
          fExp p (fun ω => (if τ ω ≤ t then (1 : ℝ) else 0) * (condExp p tag t (S (t + 1)) ω - S t ω)) :=
        Finset.sum_nonneg fun t ht =>
          Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω)
            (mul_nonneg (by split_ifs <;> norm_num)
              (by linarith [hS.2 t (Finset.mem_range.mp ht) ω]))
      linarith
    have hsplit : c * fProb p (fun ω => ∃ t ≤ T, c ≤ S t ω) +
        ∑ ω : Ω, (if ∃ t ≤ T, c ≤ S t ω then 0 else p ω * S T ω) ≤ fExp p (fun ω => S (τ ω) ω) := by
      unfold fProb fExp
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hA : ∃ t ≤ T, c ≤ S t ω
      · simp only [if_pos hA, add_zero]
        have hge : c ≤ S (τ ω) ω := hitTime_spec S T c ω hA
        nlinarith [hp ω]
      · simp only [if_neg hA, mul_zero, zero_add]
        rw [show τ ω = T from hitTime_eq_T_of_not S T c ω hA]
    have htot : fExp p (S T) =
        (∑ ω : Ω, if ∃ t ≤ T, c ≤ S t ω then p ω * S T ω else 0) +
        (∑ ω : Ω, if ∃ t ≤ T, c ≤ S t ω then 0 else p ω * S T ω) := by
      unfold fExp; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    have hsplit' : c * fProb p (fun ω => ∃ t ≤ T, c ≤ S t ω) +
        ∑ ω : Ω, (if ∃ t ≤ T, c ≤ S t ω then 0 else p ω * S T ω) ≤ fExp p (S T) :=
      le_trans hsplit htail
    rw [htot] at hsplit'
    have hle : c * fProb p (fun ω => ∃ t ≤ T, c ≤ S t ω) ≤
        ∑ ω : Ω, (if ∃ t ≤ T, c ≤ S t ω then p ω * S T ω else 0) :=
      le_of_add_le_add_right hsplit'
    exact le_trans hle (le_of_eq (Finset.sum_congr rfl fun ω _ => by
      by_cases hA : ∃ t ≤ T, c ≤ S t ω <;> simp [hA]))
  refine ⟨hsuper, ?_, hsub, ?_, ?_, ?_⟩
  -- 2. Martingale OST
  · intro M τ ⟨had, heq⟩ hτ
    exact le_antisymm
      (hsuper M τ ⟨had, fun t ht ω => le_of_eq (heq t ht ω)⟩ hτ)
      (hsub M τ ⟨had, fun t ht ω => le_of_eq (heq t ht ω).symm⟩ hτ)
  -- 4. Ville's maximal supermartingale inequality
  · intro E a hE hEnn hE0 hpsum ha
    classical
    let τ := hitTime E T (1 / a)
    have hτ : IsStoppingTime tag T τ := hitTime_isStoppingTime href hE.1 (1 / a)
    have hopt := hsuper E τ hE hτ
    have hE0_eq : fExp p (E 0) = 1 := by
      unfold fExp; simp_rw [hE0, mul_one]; exact hpsum
    have hlb : (1 / a) * fProb p (fun ω => ∃ t ≤ T, 1 / a ≤ E t ω) ≤ fExp p (fun ω => E (τ ω) ω) := by
      unfold fProb fExp
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hA : ∃ t ≤ T, 1 / a ≤ E t ω
      · simp only [if_pos hA]
        have hge : 1 / a ≤ E (τ ω) ω := hitTime_spec E T (1 / a) ω hA
        nlinarith [hp ω]
      · simp only [if_neg hA, mul_zero]
        exact mul_nonneg (hp ω) (hEnn (τ ω) (hτ.1 ω) ω)
    have h1 : (1 / a) * fProb p (fun ω => ∃ t ≤ T, 1 / a ≤ E t ω) ≤ 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt ha)
    rw [← mul_assoc, mul_one_div_cancel (ne_of_gt ha), one_mul, mul_one] at hmul
    exact hmul
  -- 5. Doob's maximal submartingale inequality
  · intro S c hS hc
    have h1 := hdoob S c hS hc
    refine ⟨h1, le_trans h1 ?_⟩
    classical
    unfold fExp
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_left (le_max_right 0 _) (hp ω)
    · exact mul_nonneg (hp ω) (le_max_left 0 _)
  -- 6. Doob's L² maximal inequality via finite layer-cake + Cauchy–Schwarz
  · intro S hS hSnn
    classical
    set Mstar : Ω → ℝ := fun ω => (Finset.range (T + 1)).sup' (by simp) (fun t => S t ω)
    have hMnn : ∀ ω, 0 ≤ Mstar ω := fun ω =>
      le_trans (hSnn 0 (Nat.zero_le T) ω)
        (Finset.le_sup' (fun t => S t ω) (by simp))
    have hM_iff : ∀ (c : ℝ) (ω : Ω), c ≤ Mstar ω ↔ ∃ t ≤ T, c ≤ S t ω := by
      intro c ω
      constructor
      · intro hle
        obtain ⟨t, ht, hst⟩ := Finset.exists_mem_eq_sup' (by simp : (Finset.range (T + 1)).Nonempty)
          (fun t => S t ω)
        exact ⟨t, Nat.lt_succ_iff.mp (Finset.mem_range.mp ht), by linarith⟩
      · rintro ⟨t, ht, hst⟩
        exact le_trans hst (Finset.le_sup' (fun t => S t ω) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)))
    -- Sort the distinct positive values of `Mstar`
    let posVals : Finset ℝ := (Finset.univ.image Mstar).filter (fun v => 0 < v)
    let L : List ℝ := posVals.sort (· ≤ ·)
    have hL_sorted : L.Pairwise (· < ·) := (List.Pairwise.and (posVals.pairwise_sort (· ≤ ·)) (posVals.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
    have hL_pos : ∀ v ∈ L, 0 < v := fun v hv =>
      (Finset.mem_filter.mp ((Finset.mem_sort _).mp hv)).2
    have hL_mem : ∀ ω, 0 < Mstar ω → Mstar ω ∈ L := fun ω hpos =>
      (Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ω), hpos⟩)
    -- Layer-cake helper for any strictly increasing list of positive reals
    have hlayer : ∀ (xs : List ℝ) (prev : ℝ),
        0 ≤ prev → xs.Pairwise (· < ·) → (∀ v ∈ xs, prev < v) →
        ∀ m : ℝ, (m = prev ∨ m ∈ xs) →
        (m ^ 2 - prev ^ 2) ≤
          2 * ∑ i : Fin xs.length, (xs.get i - if h : i.val = 0 then prev else xs.get ⟨i.val - 1, by omega⟩) *
            (if xs.get i ≤ m then xs.get i else 0) := by
      intro xs
      induction xs with
      | nil =>
        intro prev _ _ _ m hm
        rcases hm with rfl | h
        · simp
        · simp at h
      | cons v vs ih =>
        intro prev hprev hpw hgt m hm
        have hv_gt : prev < v := hgt v (by simp)
        have hvs_pw : vs.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
        have hvs_gt : ∀ w ∈ vs, v < w := (List.pairwise_cons.mp hpw).1
        have hsplit_sum :
            ∑ i : Fin (v :: vs).length,
              ((v :: vs).get i - if h : i.val = 0 then prev else (v :: vs).get ⟨i.val - 1, by omega⟩) *
                (if (v :: vs).get i ≤ m then (v :: vs).get i else 0) =
            (v - prev) * (if v ≤ m then v else 0) +
            ∑ j : Fin vs.length,
              (vs.get j - if h : j.val = 0 then v else vs.get ⟨j.val - 1, by omega⟩) *
                (if vs.get j ≤ m then vs.get j else 0) := by
          change ∑ i : Fin (vs.length + 1), _ = _
          rw [Fin.sum_univ_succ]
          refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun j _ => ?_)
          by_cases hj : j.val = 0
          · simp [hj]
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
            simp [hk]
        rw [hsplit_sum]
        rcases hm with rfl | hmem
        · have h1 : ¬ v ≤ m := not_le_of_gt hv_gt
          have h2 : ∀ j : Fin vs.length, ¬ vs.get j ≤ m := fun j =>
            not_le_of_gt (lt_trans hv_gt (hvs_gt _ (List.get_mem vs j)))
          have hsz : ∑ j : Fin vs.length,
              (vs.get j - if h : j.val = 0 then v else vs.get ⟨j.val - 1, by omega⟩) *
                (if vs.get j ≤ m then vs.get j else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by rw [if_neg (h2 j), mul_zero]
          rw [if_neg h1, hsz, mul_zero, add_zero, mul_zero, sub_self]
        · rcases List.mem_cons.mp hmem with rfl | hmem_vs
          · have h2 : ∀ j : Fin vs.length, ¬ vs.get j ≤ m := fun j =>
              not_le_of_gt (hvs_gt _ (List.get_mem vs j))
            have hsz : ∑ j : Fin vs.length,
                (vs.get j - if h : j.val = 0 then m else vs.get ⟨j.val - 1, by omega⟩) *
                  (if vs.get j ≤ m then vs.get j else 0) = 0 :=
              Finset.sum_eq_zero fun j _ => by rw [if_neg (h2 j), mul_zero]
            rw [if_pos (le_refl m), hsz, add_zero]
            nlinarith
          · have hvm : v ≤ m := le_of_lt (hvs_gt m hmem_vs)
            have hrec := ih v (by linarith) hvs_pw hvs_gt m (Or.inr hmem_vs)
            simp only [if_pos hvm]
            nlinarith
    have hlayer_lin : ∀ (xs : List ℝ) (prev : ℝ),
        0 ≤ prev → xs.Pairwise (· < ·) → (∀ v ∈ xs, prev < v) →
        ∀ m : ℝ, (m = prev ∨ m ∈ xs) →
        ∑ i : Fin xs.length, (xs.get i - if h : i.val = 0 then prev else xs.get ⟨i.val - 1, by omega⟩) *
          (if xs.get i ≤ m then (1 : ℝ) else 0) = m - prev := by
      intro xs
      induction xs with
      | nil =>
        intro prev _ _ _ m hm
        rcases hm with rfl | h
        · simp
        · simp at h
      | cons v vs ih =>
        intro prev hprev hpw hgt m hm
        have hv_gt : prev < v := hgt v (by simp)
        have hvs_pw : vs.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
        have hvs_gt : ∀ w ∈ vs, v < w := (List.pairwise_cons.mp hpw).1
        change ∑ i : Fin (vs.length + 1), _ = _
        rw [Fin.sum_univ_succ]
        have htail :
            ∑ j : Fin vs.length,
              ((v :: vs).get j.succ - if h : j.succ.val = 0 then prev else (v :: vs).get ⟨j.succ.val - 1, by have := j.isLt; simp; omega⟩) *
                (if (v :: vs).get j.succ ≤ m then (1 : ℝ) else 0) =
            ∑ j : Fin vs.length,
              (vs.get j - if h : j.val = 0 then v else vs.get ⟨j.val - 1, by omega⟩) *
                (if vs.get j ≤ m then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun j _ => by
            by_cases hj : j.val = 0
            · simp [hj]
            · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
              simp [hk]
        rw [htail]
        rcases hm with rfl | hmem
        · have h1 : ¬ v ≤ m := not_le_of_gt hv_gt
          have h2 : ∀ j : Fin vs.length, ¬ vs.get j ≤ m := fun j =>
            not_le_of_gt (lt_trans hv_gt (hvs_gt _ (List.get_mem vs j)))
          have hsz : ∑ j : Fin vs.length,
              (vs.get j - if h : j.val = 0 then v else vs.get ⟨j.val - 1, by omega⟩) *
                (if vs.get j ≤ m then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by rw [if_neg (h2 j), mul_zero]
          rw [hsz, add_zero]
          simp only [Fin.val_zero, dite_true, List.get_eq_getElem,
            List.getElem_cons_zero, if_neg h1, mul_zero, sub_self]
        · rcases List.mem_cons.mp hmem with rfl | hmem_vs
          · have h2 : ∀ j : Fin vs.length, ¬ vs.get j ≤ m := fun j =>
              not_le_of_gt (hvs_gt _ (List.get_mem vs j))
            have hsz : ∑ j : Fin vs.length,
                (vs.get j - if h : j.val = 0 then m else vs.get ⟨j.val - 1, by omega⟩) *
                  (if vs.get j ≤ m then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun j _ => by rw [if_neg (h2 j), mul_zero]
            rw [hsz, add_zero]
            simp only [Fin.val_zero, dite_true, List.get_eq_getElem,
              List.getElem_cons_zero, if_pos (le_refl m), mul_one]
          · have hvm : v ≤ m := le_of_lt (hvs_gt m hmem_vs)
            have hrec := ih v (by linarith) hvs_pw hvs_gt m (Or.inr hmem_vs)
            simp only [Fin.val_zero, dite_true, List.get_eq_getElem,
              List.getElem_cons_zero, if_pos hvm, mul_one] at hrec ⊢
            linarith
    have hM_in : ∀ ω, Mstar ω = 0 ∨ Mstar ω ∈ L := fun ω =>
      (eq_or_lt_of_le (hMnn ω)).elim (fun h => Or.inl h.symm) (fun h => Or.inr (hL_mem ω h))
    let stepW : Fin L.length → ℝ := fun i =>
      L.get i - if h : i.val = 0 then 0 else L.get ⟨i.val - 1, by omega⟩
    have hstepW_nn : ∀ i : Fin L.length, 0 ≤ stepW i := fun i => by
      dsimp only [stepW]
      split_ifs with hi
      · linarith [hL_pos _ (List.get_mem L i)]
      · have hlt : i.val - 1 < i.val := by omega
        exact sub_nonneg.mpr (le_of_lt ((List.pairwise_iff_get.mp hL_sorted) ⟨i.val - 1, by omega⟩ i hlt))
    have hM2_le : fExp p (fun ω => (Mstar ω) ^ 2) ≤ 2 * fExp p (fun ω => Mstar ω * S T ω) := by
      calc fExp p (fun ω => (Mstar ω) ^ 2)
          ≤ 2 * ∑ i : Fin L.length, stepW i * (L.get i * fProb p (fun ω => L.get i ≤ Mstar ω)) := by
              unfold fExp fProb
              calc ∑ ω : Ω, p ω * (Mstar ω) ^ 2
                  ≤ ∑ ω : Ω, p ω * (2 * ∑ i : Fin L.length,
                      stepW i * (if L.get i ≤ Mstar ω then L.get i else 0)) :=
                    Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
                      (by simpa [stepW] using hlayer L 0 (le_refl 0) hL_sorted hL_pos (Mstar ω) (hM_in ω)) (hp ω)
                _ = 2 * ∑ i : Fin L.length, stepW i *
                      (L.get i * ∑ ω : Ω, if L.get i ≤ Mstar ω then p ω else 0) := by
                    simp_rw [← mul_assoc, mul_comm (p _) 2, mul_assoc, ← Finset.mul_sum]
                    congr 1
                    simp_rw [Finset.mul_sum]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
        _ ≤ 2 * ∑ i : Fin L.length, stepW i *
              ∑ ω : Ω, (if L.get i ≤ Mstar ω then p ω * S T ω else 0) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left ?_ (hstepW_nn i)) (by norm_num)
              have hd := hdoob S (L.get i) hS (hL_pos _ (List.get_mem L i))
              have hprob_eq : fProb p (fun ω => L.get i ≤ Mstar ω) =
                  fProb p (fun ω => ∃ t ≤ T, L.get i ≤ S t ω) := by
                unfold fProb; refine Finset.sum_congr rfl fun ω _ => by simp [hM_iff]
              rw [hprob_eq]
              refine le_trans hd (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_))
              by_cases hA : ∃ t ≤ T, L.get i ≤ S t ω
              · rw [if_pos hA, if_pos ((hM_iff (L.get i) ω).mpr hA)]
              · rw [if_neg hA, if_neg (fun h => hA ((hM_iff (L.get i) ω).mp h))]
        _ = 2 * fExp p (fun ω => Mstar ω * S T ω) := by
              congr 1; unfold fExp
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ω _ => ?_
              have hl := hlayer_lin L 0 (le_refl 0) hL_sorted hL_pos (Mstar ω) (hM_in ω)
              rw [sub_zero] at hl
              calc ∑ i : Fin L.length, stepW i * (if L.get i ≤ Mstar ω then p ω * S T ω else 0)
                  = (∑ i : Fin L.length, stepW i * (if L.get i ≤ Mstar ω then (1 : ℝ) else 0)) *
                      (p ω * S T ω) := by
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
                _ = p ω * (Mstar ω * S T ω) := by
                      change (∑ i : Fin L.length, (L.get i - if h : i.val = 0 then 0 else L.get ⟨i.val - 1, by omega⟩) *
                        (if L.get i ≤ Mstar ω then (1 : ℝ) else 0)) * (p ω * S T ω) = _
                      rw [hl]; ring
    have hcs : (fExp p (fun ω => Mstar ω * S T ω)) ^ 2 ≤
        fExp p (fun ω => (Mstar ω) ^ 2) * fExp p (fun ω => (S T ω) ^ 2) := by
      unfold fExp
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun ω => Real.sqrt (p ω) * Mstar ω) (fun ω => Real.sqrt (p ω) * S T ω)
      have h1 : ∀ ω, (Real.sqrt (p ω) * Mstar ω) * (Real.sqrt (p ω) * S T ω) =
          p ω * (Mstar ω * S T ω) := fun ω => by
        rw [show (Real.sqrt (p ω) * Mstar ω) * (Real.sqrt (p ω) * S T ω) =
          (Real.sqrt (p ω)) ^ 2 * (Mstar ω * S T ω) by ring, Real.sq_sqrt (hp ω)]
      have h2 : ∀ ω, (Real.sqrt (p ω) * Mstar ω) ^ 2 = p ω * (Mstar ω) ^ 2 := fun ω => by
        rw [mul_pow, Real.sq_sqrt (hp ω)]
      have h3 : ∀ ω, (Real.sqrt (p ω) * S T ω) ^ 2 = p ω * (S T ω) ^ 2 := fun ω => by
        rw [mul_pow, Real.sq_sqrt (hp ω)]
      simp_rw [h1, h2, h3] at h; exact h
    have hEM2_nn : 0 ≤ fExp p (fun ω => (Mstar ω) ^ 2) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)
    have hES2_nn : 0 ≤ fExp p (fun ω => (S T ω) ^ 2) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)
    have hsq : (fExp p (fun ω => (Mstar ω) ^ 2)) ^ 2 ≤
        4 * fExp p (fun ω => (Mstar ω) ^ 2) * fExp p (fun ω => (S T ω) ^ 2) := by
      nlinarith [hM2_le, hcs, hEM2_nn]
    nlinarith

/-! ### 2. Azuma–Hoeffding (via `D40.hoeffding_cgf_le`), Bernstein / Freedman & McDiarmid -/

/-- Elementary **Bernstein MGF inequality**: `exp x ≤ 1 + x + x² / (2 (1 - x / 3))`
for ALL `x < 3` (both positive and negative `x`!). -/
lemma exp_le_bernstein {x : ℝ} (hx : x < 3) :
    Real.exp x ≤ 1 + x + x ^ 2 / (2 * (1 - x / 3)) := by
  let h : ℝ → ℝ := fun u => (1 - u / 3) * Real.exp u - (1 + 2 * u / 3 + u ^ 2 / 6)
  let h1 : ℝ → ℝ := fun u => (2 / 3 - u / 3) * Real.exp u - (2 / 3 + u / 3)
  let h2 : ℝ → ℝ := fun u => (1 / 3 - u / 3) * Real.exp u - 1 / 3
  let h3 : ℝ → ℝ := fun u => -(u / 3) * Real.exp u
  have hd_h : ∀ u, HasDerivAt h (h1 u) u := fun u => by
    have ha : HasDerivAt (fun z : ℝ => 1 - z / 3) (-1 / 3) u := by
      convert (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).div_const 3) using 1; ring
    have hb : HasDerivAt (fun z : ℝ => 1 + 2 * z / 3 + z ^ 2 / 6) (2 / 3 + u / 3) u := by
      have hp1 : HasDerivAt (fun z : ℝ => 2 * z / 3) (2 / 3) u := by
        convert ((hasDerivAt_id u).const_mul 2).div_const 3 using 1; ring
      have hp2 : HasDerivAt (fun z : ℝ => z ^ 2 / 6) (u / 3) u :=
        (((hasDerivAt_id u).pow 2).div_const 6).congr_deriv (by norm_num; ring)
      simpa using ((hasDerivAt_const u (1 : ℝ)).add hp1).add hp2
    convert (ha.mul (Real.hasDerivAt_exp u)).sub hb using 1; simp only [h1]; ring
  have hd_h1 : ∀ u, HasDerivAt h1 (h2 u) u := fun u => by
    have ha : HasDerivAt (fun z : ℝ => 2 / 3 - z / 3) (-1 / 3) u := by
      convert (hasDerivAt_const u (2 / 3 : ℝ)).sub ((hasDerivAt_id u).div_const 3) using 1; ring
    have hb : HasDerivAt (fun z : ℝ => 2 / 3 + z / 3) (1 / 3) u := by
      convert (hasDerivAt_const u (2 / 3 : ℝ)).add ((hasDerivAt_id u).div_const 3) using 1; ring
    convert (ha.mul (Real.hasDerivAt_exp u)).sub hb using 1; simp only [h2]; ring
  have hd_h2 : ∀ u, HasDerivAt h2 (h3 u) u := fun u => by
    have ha : HasDerivAt (fun z : ℝ => 1 / 3 - z / 3) (-1 / 3) u := by
      convert (hasDerivAt_const u (1 / 3 : ℝ)).sub ((hasDerivAt_id u).div_const 3) using 1; ring
    convert (ha.mul (Real.hasDerivAt_exp u)).sub_const (1 / 3 : ℝ) using 1; simp only [h3]; ring
  have hh2_np : ∀ u, h2 u ≤ 0 := by
    intro u
    by_cases hu : 0 ≤ u
    · have hanti : AntitoneOn h2 (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun z _ => (hd_h2 z).continuousAt.continuousWithinAt)
          (fun z _ => (hd_h2 z).differentiableAt.differentiableWithinAt)
          (fun z hz => by
            rw [(hd_h2 z).deriv]; simp only [h3]
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith [show 0 ≤ z from le_of_lt (by simpa using hz)])
              (le_of_lt (Real.exp_pos _)))
      have := hanti Set.left_mem_Ici hu hu
      simpa [h2] using this
    · have hmono : MonotoneOn h2 (Set.Iic 0) :=
        monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun z _ => (hd_h2 z).continuousAt.continuousWithinAt)
          (fun z _ => (hd_h2 z).differentiableAt.differentiableWithinAt)
          (fun z hz => by
            rw [(hd_h2 z).deriv]; simp only [h3]
            exact mul_nonneg (by linarith [show z ≤ 0 from le_of_lt (by simpa using hz)])
              (le_of_lt (Real.exp_pos _)))
      have := hmono (le_of_not_ge hu) Set.right_mem_Iic (le_of_not_ge hu)
      simpa [h2] using this
  have hanti_h1 : Antitone h1 := antitone_of_deriv_nonpos
    (fun u => (hd_h1 u).differentiableAt)
    (fun u => by rw [(hd_h1 u).deriv]; exact hh2_np u)
  have hh_le0 : h x ≤ 0 := by
    by_cases hx0 : 0 ≤ x
    · have hanti : AntitoneOn h (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun z _ => (hd_h z).continuousAt.continuousWithinAt)
          (fun z _ => (hd_h z).differentiableAt.differentiableWithinAt)
          (fun z hz => by
            rw [(hd_h z).deriv]
            have : h1 z ≤ h1 0 := hanti_h1 (le_of_lt (by simpa using hz))
            simpa [h1] using this)
      have := hanti Set.left_mem_Ici hx0 hx0
      simpa [h] using this
    · have hmono : MonotoneOn h (Set.Iic 0) :=
        monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun z _ => (hd_h z).continuousAt.continuousWithinAt)
          (fun z _ => (hd_h z).differentiableAt.differentiableWithinAt)
          (fun z hz => by
            rw [(hd_h z).deriv]
            have : h1 0 ≤ h1 z := hanti_h1 (le_of_lt (by simpa using hz))
            simpa [h1] using this)
      have := hmono (le_of_not_ge hx0) Set.right_mem_Iic (le_of_not_ge hx0)
      simpa [h] using this
  have hden : 0 < 1 - x / 3 := by linarith
  have hrel : (1 - x / 3) * Real.exp x ≤ 1 + 2 * x / 3 + x ^ 2 / 6 := by
    dsimp only [h] at hh_le0; linarith
  have hdiv := (le_div_iff₀' hden).mpr hrel
  have heq : (1 + 2 * x / 3 + x ^ 2 / 6) / (1 - x / 3) = 1 + x + x ^ 2 / (2 * (1 - x / 3)) := by
    have h2 : 2 * (1 - x / 3) ≠ 0 := by linarith
    rw [eq_comm, add_div' _ _ _ h2, div_eq_div_iff h2 (ne_of_gt hden)]
    ring
  linarith

/-- One-step conditional Hoeffding MGF bound reusing `D40.hoeffding_cgf_le`! -/
lemma condExp_exp_hoeffding {Ω α : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (tag : ℕ → Ω → α) (t : ℕ) {D : Ω → ℝ} {a b : ℝ}
    (hmean : ∀ ω, condExp p tag t D ω = 0)
    (hbd : ∀ ω, a ≤ D ω ∧ D ω ≤ b) (η : ℝ) (ω : Ω) :
    condExp p tag t (fun ω' => Real.exp (η * D ω')) ω ≤ Real.exp (η ^ 2 * (b - a) ^ 2 / 8) := by
  classical
  set F := fiber tag t ω
  set Psum := ∑ ω' ∈ F, p ω'
  by_cases hP : Psum = 0
  · dsimp only [condExp]; rw [show ∑ ω' ∈ fiber tag t ω, p ω' = 0 from hP, div_zero]
    exact le_of_lt (Real.exp_pos _)
  · have hPpos : 0 < Psum := lt_of_le_of_ne (Finset.sum_nonneg fun ω' _ => hp ω') (Ne.symm hP)
    let e := Fintype.equivFinOfCardEq (show Fintype.card F = F.card from Fintype.card_coe F)
    let q : Fin F.card → ℝ := fun i => p (e.symm i).1 / Psum
    let ℓ : Fin F.card → ℝ := fun i => D (e.symm i).1
    have hq : IsSimplex q := by
      refine ⟨fun i => div_nonneg (hp _) (le_of_lt hPpos), ?_⟩
      simp only [q, ← Finset.sum_div]
      have : ∑ i : Fin F.card, p (e.symm i).1 = Psum := by
        rw [Equiv.sum_comp e.symm (fun x : F => p x.1), Finset.sum_coe_sort]
      rw [this, div_self hP]
    have hℓ_bd : ∀ i, a ≤ ℓ i ∧ ℓ i ≤ b := fun i => hbd _
    have hhoeff := hoeffding_cgf_le hq ℓ hℓ_bd (-η)
    have hmean_q : ∑ i : Fin F.card, q i * ℓ i = 0 := by
      simp only [q, ℓ, div_mul_eq_mul_div, ← Finset.sum_div]
      have : ∑ i : Fin F.card, p (e.symm i).1 * D (e.symm i).1 = ∑ ω' ∈ F, p ω' * D ω' := by
        rw [Equiv.sum_comp e.symm (fun x : F => p x.1 * D x.1), Finset.sum_coe_sort F (fun ω' => p ω' * D ω')]
      rw [this]; exact hmean ω
    have hZ_eq : mwuZ q ℓ (-η) = condExp p tag t (fun ω' => Real.exp (η * D ω')) ω := by
      unfold mwuZ condExp
      simp only [q, ℓ, neg_neg, div_mul_eq_mul_div, ← Finset.sum_div]
      have : ∑ i : Fin F.card, p (e.symm i).1 * Real.exp (η * D (e.symm i).1) =
          ∑ ω' ∈ F, p ω' * Real.exp (η * D ω') := by
        rw [Equiv.sum_comp e.symm (fun x : F => p x.1 * Real.exp (η * D x.1)), Finset.sum_coe_sort F (fun ω' => p ω' * Real.exp (η * D ω'))]
      rw [this]
    have hZ_pos : 0 < mwuZ q ℓ (-η) := by
      rw [hZ_eq]
      have : 0 < ∑ ω' ∈ F, p ω' * Real.exp (η * D ω') := by
        obtain ⟨ω₁, hω₁, hpos1⟩ : ∃ ω' ∈ F, 0 < p ω' := by
          by_contra hall; push_neg at hall
          exact hP (Finset.sum_eq_zero fun ω' hω' => le_antisymm (hall ω' hω') (hp ω'))
        exact Finset.sum_pos' (fun ω' _ => mul_nonneg (hp ω') (le_of_lt (Real.exp_pos _)))
          ⟨ω₁, hω₁, mul_pos hpos1 (Real.exp_pos _)⟩
      exact div_pos this hPpos
    rw [hZ_eq, hmean_q, mul_zero, zero_add, neg_sq] at hhoeff
    have hZ_pos' : 0 < condExp p tag t (fun ω' => Real.exp (η * D ω')) ω := hZ_eq ▸ hZ_pos
    exact (Real.log_le_iff_le_exp hZ_pos').mp hhoeff

/-- **Fiber-adaptive Azuma–Hoeffding MGF bound**: works even when `[a(ω), b(ω)]` depends on `ℱ_t`
(needed directly for McDiarmid!). -/
lemma condExp_exp_hoeffding_adapted {Ω α : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (tag : ℕ → Ω → α) (t : ℕ) {D a b : Ω → ℝ} {c : ℝ}
    (ha : Adapted tag t a) (hb : Adapted tag t b)
    (hmean : ∀ ω, condExp p tag t D ω = 0)
    (hbd : ∀ ω, a ω ≤ D ω ∧ D ω ≤ b ω)
    (hw : ∀ ω, b ω - a ω ≤ c) (hc : 0 ≤ c) (η : ℝ) (ω : Ω) :
    condExp p tag t (fun ω' => Real.exp (η * D ω')) ω ≤ Real.exp (η ^ 2 * c ^ 2 / 8) := by
  classical
  set F := fiber tag t ω
  set Psum := ∑ ω' ∈ F, p ω'
  by_cases hP : Psum = 0
  · dsimp only [condExp]; rw [show ∑ ω' ∈ fiber tag t ω, p ω' = 0 from hP, div_zero]; exact le_of_lt (Real.exp_pos _)
  · have hPpos : 0 < Psum := lt_of_le_of_ne (Finset.sum_nonneg fun ω' _ => hp ω') (Ne.symm hP)
    let e := Fintype.equivFinOfCardEq (show Fintype.card F = F.card from Fintype.card_coe F)
    let q : Fin F.card → ℝ := fun i => p (e.symm i).1 / Psum
    let ℓ : Fin F.card → ℝ := fun i => D (e.symm i).1
    have hq : IsSimplex q := by
      refine ⟨fun i => div_nonneg (hp _) (le_of_lt hPpos), ?_⟩
      simp only [q, ← Finset.sum_div]
      have : ∑ i : Fin F.card, p (e.symm i).1 = Psum := by
        rw [Equiv.sum_comp e.symm (fun x : F => p x.1), Finset.sum_coe_sort]
      rw [this, div_self hP]
    have hℓ_bd : ∀ i, a ω ≤ ℓ i ∧ ℓ i ≤ b ω := fun i => by
      have htag : tag t (e.symm i).1 = tag t ω := (Finset.mem_filter.mp (e.symm i).2).2
      rw [← ha _ ω htag, ← hb _ ω htag]
      exact hbd _
    have hhoeff := hoeffding_cgf_le hq ℓ hℓ_bd (-η)
    have hmean_q : ∑ i : Fin F.card, q i * ℓ i = 0 := by
      simp only [q, ℓ, div_mul_eq_mul_div, ← Finset.sum_div]
      have : ∑ i : Fin F.card, p (e.symm i).1 * D (e.symm i).1 = ∑ ω' ∈ F, p ω' * D ω' := by
        rw [Equiv.sum_comp e.symm (fun x : F => p x.1 * D x.1), Finset.sum_coe_sort F (fun ω' => p ω' * D ω')]
      rw [this]; exact hmean ω
    have hZ_eq : mwuZ q ℓ (-η) = condExp p tag t (fun ω' => Real.exp (η * D ω')) ω := by
      unfold mwuZ condExp
      simp only [q, ℓ, neg_neg, div_mul_eq_mul_div, ← Finset.sum_div]
      have : ∑ i : Fin F.card, p (e.symm i).1 * Real.exp (η * D (e.symm i).1) =
          ∑ ω' ∈ F, p ω' * Real.exp (η * D ω') := by
        rw [Equiv.sum_comp e.symm (fun x : F => p x.1 * Real.exp (η * D x.1)), Finset.sum_coe_sort F (fun ω' => p ω' * Real.exp (η * D ω'))]
      rw [this]
    have hZ_pos : 0 < condExp p tag t (fun ω' => Real.exp (η * D ω')) ω := by
      unfold condExp
      obtain ⟨ω₁, hω₁, hpos1⟩ : ∃ ω' ∈ F, 0 < p ω' := by
        by_contra hall; push_neg at hall
        exact hP (Finset.sum_eq_zero fun ω' hω' => le_antisymm (hall ω' hω') (hp ω'))
      exact div_pos
        (Finset.sum_pos' (fun ω' _ => mul_nonneg (hp ω') (le_of_lt (Real.exp_pos _)))
          ⟨ω₁, hω₁, mul_pos hpos1 (Real.exp_pos _)⟩) hPpos
    rw [hZ_eq, hmean_q, mul_zero, zero_add, neg_sq] at hhoeff
    have h1 := (Real.log_le_iff_le_exp hZ_pos).mp hhoeff
    have hwidth : (b ω - a ω) ^ 2 ≤ c ^ 2 := by
      have hnn : 0 ≤ b ω - a ω := by linarith [(hbd ω).1, (hbd ω).2]
      exact pow_le_pow_left₀ hnn (hw ω) 2
    exact le_trans h1 (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg η, hwidth]))

/-- Chernoff–Markov tail helper: `P(X ≥ ε) ≤ exp(-η ε) · 𝔼[exp(η X)]` for `η ≥ 0`. -/
lemma markov_exp {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (X : Ω → ℝ) {η ε : ℝ} (hη : 0 ≤ η) :
    fProb p (fun ω => ε ≤ X ω) ≤ Real.exp (-η * ε) * fExp p (fun ω => Real.exp (η * X ω)) := by
  classical
  unfold fProb fExp
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : ε ≤ X ω
  · simp only [if_pos h]
    have hexp : 1 ≤ Real.exp (-η * ε + η * X ω) := Real.one_le_exp (by nlinarith)
    rw [Real.exp_add] at hexp
    have := mul_le_mul_of_nonneg_left hexp (hp ω)
    linarith
  · simp only [if_neg h]
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) (mul_nonneg (hp ω) (le_of_lt (Real.exp_pos _)))

/-- Product-space expectation & marginal probability for McDiarmid. -/
noncomputable def prodWeight {n : ℕ} {A : Type*} (q : Fin n → A → ℝ) (x : Fin n → A) : ℝ :=
  ∏ i : Fin n, q i (x i)

/-- Exposure filtration on `Fin n → A`: reveals coordinates `0, ..., t - 1`. -/
def exposureTag {n : ℕ} {A : Type*} (t : ℕ) (x : Fin n → A) : Fin n → Option A :=
  fun i => if i.val < t then some (x i) else none

lemma exposureTag_refines {n : ℕ} {A : Type*} : Refines (exposureTag (n := n) (A := A)) := by
  intro t x₁ x₂ h
  funext i
  have hi := congr_fun h i
  simp only [exposureTag] at hi ⊢
  split_ifs with ht
  · have ht' : i.val < t + 1 := Nat.lt_succ_of_lt ht
    simp [ht'] at hi
    exact congrArg some hi
  · rfl

/-- Backward marginal expectation recursion: integrates out coordinates `t, t+1, ..., n-1`. -/
noncomputable def margExp {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (q : Fin n → A → ℝ) (f : (Fin n → A) → ℝ) : ℕ → (Fin n → A) → ℝ
  | k =>
    if h : k < n then
      fun x => ∑ a : A, q ⟨k, h⟩ a * margExp q f (k + 1) (Function.update x ⟨k, h⟩ a)
    else
      f
termination_by k => n - k

lemma margExp_of_ge {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (q : Fin n → A → ℝ) (f : (Fin n → A) → ℝ) {k : ℕ} (hk : n ≤ k) :
    margExp q f k = f := by
  rw [margExp, dif_neg (not_lt_of_ge hk)]

lemma margExp_step {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (q : Fin n → A → ℝ) (f : (Fin n → A) → ℝ) {k : ℕ} (hk : k < n) (x : Fin n → A) :
    margExp q f k x = ∑ a : A, q ⟨k, hk⟩ a * margExp q f (k + 1) (Function.update x ⟨k, hk⟩ a) := by
  rw [margExp, dif_pos hk]

lemma margExp_adapted {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (q : Fin n → A → ℝ) (f : (Fin n → A) → ℝ) (t : ℕ) :
    Adapted (exposureTag (n := n) (A := A)) t (margExp q f t) := by
  have haux : ∀ m : ℕ, ∀ k : ℕ, n - k = m →
      ∀ x₁ x₂ : Fin n → A, (∀ i : Fin n, i.val < k → x₁ i = x₂ i) →
      margExp q f k x₁ = margExp q f k x₂ := by
    intro m
    induction m with
    | zero =>
      intro k hk x₁ x₂ heq
      rw [margExp_of_ge q f (by omega)]
      congr 1; funext i; exact heq i (by omega)
    | succ m ih =>
      intro k hk x₁ x₂ heq
      have hklt : k < n := by omega
      rw [margExp_step q f hklt x₁, margExp_step q f hklt x₂]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      refine ih (k + 1) (by omega) _ _ fun i hi => ?_
      by_cases hik : i = ⟨k, hklt⟩
      · subst hik; simp
      · have hne : i.val ≠ k := fun h => hik (Fin.ext h)
        simp only [Function.update_of_ne hik]
        exact heq i (by omega)
  intro x₁ x₂ htag
  refine haux (n - t) t rfl x₁ x₂ fun i hi => ?_
  have := congr_fun htag i
  simp [exposureTag, hi] at this
  exact this

lemma margExp_bounded_diff {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (q : Fin n → A → ℝ) (f : (Fin n → A) → ℝ) (c : Fin n → ℝ)
    (hqnn : ∀ i a, 0 ≤ q i a) (hqsum : ∀ i, ∑ a : A, q i a = 1)
    (hdiff : ∀ (i : Fin n) (x : Fin n → A) (a : A), |f x - f (Function.update x i a)| ≤ c i) :
    ∀ k ≤ n, ∀ (i : Fin n) (x : Fin n → A) (a : A),
      |margExp q f k x - margExp q f k (Function.update x i a)| ≤ c i := by
  have haux : ∀ m : ℕ, ∀ k : ℕ, n - k = m →
      ∀ (i : Fin n) (x : Fin n → A) (a : A),
      |margExp q f k x - margExp q f k (Function.update x i a)| ≤ c i := by
    intro m
    induction m with
    | zero =>
      intro k hk i x a
      rw [margExp_of_ge q f (by omega)]
      exact hdiff i x a
    | succ m ih =>
      intro k hk i x a
      have hklt : k < n := by omega
      rw [margExp_step q f hklt x, margExp_step q f hklt (Function.update x i a)]
      by_cases hik : i = ⟨k, hklt⟩
      · subst hik
        have : ∀ b : A, Function.update (Function.update x ⟨k, hklt⟩ a) ⟨k, hklt⟩ b =
            Function.update x ⟨k, hklt⟩ b := fun b => Function.update_idem a b x
        simp_rw [this, sub_self, abs_zero]
        have := hdiff ⟨k, hklt⟩ x a
        linarith [abs_nonneg (f x - f (Function.update x ⟨k, hklt⟩ a))]
      · rw [← Finset.sum_sub_distrib]
        calc |∑ b : A, (q ⟨k, hklt⟩ b * margExp q f (k + 1) (Function.update x ⟨k, hklt⟩ b) -
                q ⟨k, hklt⟩ b * margExp q f (k + 1) (Function.update (Function.update x i a) ⟨k, hklt⟩ b))|
            ≤ ∑ b : A, q ⟨k, hklt⟩ b *
                |margExp q f (k + 1) (Function.update x ⟨k, hklt⟩ b) -
                 margExp q f (k + 1) (Function.update (Function.update x ⟨k, hklt⟩ b) i a)| := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
                rw [Function.update_comm hik, ← mul_sub, abs_mul, abs_of_nonneg (hqnn _ _)]
          _ ≤ ∑ b : A, q ⟨k, hklt⟩ b * c i :=
                Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
                  (ih (k + 1) (by omega) i (Function.update x ⟨k, hklt⟩ b) a) (hqnn _ _)
          _ = c i := by rw [← Finset.sum_mul, hqsum, one_mul]
  intro k _ i x a
  exact haux (n - k) k rfl i x a

lemma margExp_zero_eq_fExp {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (q : Fin n → A → ℝ) (f : (Fin n → A) → ℝ) (x₀ : Fin n → A) :
    margExp q f 0 x₀ = fExp (prodWeight q) f := by
  have haux : ∀ m : ℕ, ∀ k : ℕ, n - k = m → ∀ x : Fin n → A,
      margExp q f k x =
        ∑ y : Fin n → A,
          (∏ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val), q j (y j)) *
          (if ∀ j : Fin n, j.val < k → y j = x j then f y else 0) := by
    intro m
    induction m with
    | zero =>
      intro k hk x
      rw [margExp_of_ge q f (by omega)]
      have hfilt : Finset.univ.filter (fun j : Fin n => k ≤ j.val) = ∅ := by
        ext j; simp; omega
      rw [hfilt]
      simp only [Finset.prod_empty, one_mul]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx
        have hnot : ¬ ∀ j : Fin n, j.val < k → y j = x j := fun h =>
          hyx (funext fun j => h j (by omega))
        simp [hnot]
      · intro h; exact (h (Finset.mem_univ x)).elim
    | succ m ih =>
      intro k hk x
      have hklt : k < n := by omega
      rw [margExp_step q f hklt x]
      have hrec : ∀ a : A, margExp q f (k + 1) (Function.update x ⟨k, hklt⟩ a) =
          ∑ y : Fin n → A,
            (∏ j ∈ Finset.univ.filter (fun j : Fin n => k + 1 ≤ j.val), q j (y j)) *
            (if (∀ j : Fin n, j.val < k → y j = x j) ∧ y ⟨k, hklt⟩ = a then f y else 0) := by
        intro a
        rw [ih (k + 1) (by omega)]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        have hiff : (∀ j : Fin n, j.val < k + 1 → y j = Function.update x ⟨k, hklt⟩ a j) ↔
            ((∀ j : Fin n, j.val < k → y j = x j) ∧ y ⟨k, hklt⟩ = a) := by
          constructor
          · intro h
            refine ⟨fun j hj => ?_, by simpa using h ⟨k, hklt⟩ (Nat.lt_succ_self k)⟩
            have hne : j ≠ ⟨k, hklt⟩ := fun heq => by subst heq; exact lt_irrefl k hj
            simpa [Function.update_of_ne hne] using h j (Nat.lt_succ_of_lt hj)
          · rintro ⟨hlt, heq⟩ j hj
            by_cases hjk : j = ⟨k, hklt⟩
            · subst hjk; simpa using heq
            · have : j.val < k := by
                have : j.val ≠ k := fun h => hjk (Fin.ext h); omega
              simpa [Function.update_of_ne hjk] using hlt j this
        simp [hiff]
      simp_rw [hrec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (y ⟨k, hklt⟩)]
      · have hprod : q ⟨k, hklt⟩ (y ⟨k, hklt⟩) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin n => k + 1 ≤ j.val), q j (y j) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val), q j (y j) := by
          have hins : Finset.univ.filter (fun j : Fin n => k ≤ j.val) =
              insert ⟨k, hklt⟩ (Finset.univ.filter (fun j : Fin n => k + 1 ≤ j.val)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          rw [hins, Finset.prod_insert (by simp)]
        by_cases hcond : ∀ j : Fin n, j.val < k → y j = x j
        · rw [← mul_assoc, hprod]; simp
        · simp [hcond]
      · intro a _ ha
        simp [ha.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
  rw [haux n 0 rfl x₀]
  unfold fExp prodWeight
  simp

lemma margExp_condExp_eq {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (q : Fin n → A → ℝ) (hqsum : ∀ i, ∑ a : A, q i a = 1) (f : (Fin n → A) → ℝ)
    {k : ℕ} (hk : k < n) (x : Fin n → A)
    (hP : ∑ y ∈ fiber (exposureTag (n := n) (A := A)) k x, prodWeight q y ≠ 0) :
    condExp (prodWeight q) exposureTag k (margExp q f (k + 1)) x = margExp q f k x := by
  have hnum : ∑ y ∈ fiber (exposureTag (n := n) (A := A)) k x,
      prodWeight q y * margExp q f (k + 1) y =
      (∑ y ∈ fiber (exposureTag (n := n) (A := A)) k x, prodWeight q y) * margExp q f k x := by
    have hsplit : ∀ g : (Fin n → A) → ℝ,
        ∑ y ∈ fiber (exposureTag (n := n) (A := A)) k x, prodWeight q y * g y =
        ∑ a : A, ∑ y ∈ (fiber (exposureTag (n := n) (A := A)) k x).filter (fun y => y ⟨k, hk⟩ = a),
          prodWeight q y * g y := fun g => by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun y _ => Finset.mem_univ (y ⟨k, hk⟩)) _
    have hsub_sum : ∀ (a : A),
        ∑ y ∈ (fiber (exposureTag (n := n) (A := A)) k x).filter (fun y => y ⟨k, hk⟩ = a),
          prodWeight q y =
        q ⟨k, hk⟩ a *
          ∑ y ∈ (fiber (exposureTag (n := n) (A := A)) k x).filter (fun y => y ⟨k, hk⟩ = a),
            ∏ j ∈ Finset.univ.erase ⟨k, hk⟩, q j (y j) := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hya : y ⟨k, hk⟩ = a := (Finset.mem_filter.mp hy).2
      unfold prodWeight
      rw [← Finset.mul_prod_erase Finset.univ (fun j => q j (y j)) (Finset.mem_univ ⟨k, hk⟩), hya]
    have hindep : ∀ a₁ a₂ : A,
        ∑ y ∈ (fiber (exposureTag (n := n) (A := A)) k x).filter (fun y => y ⟨k, hk⟩ = a₁),
          ∏ j ∈ Finset.univ.erase ⟨k, hk⟩, q j (y j) =
        ∑ y ∈ (fiber (exposureTag (n := n) (A := A)) k x).filter (fun y => y ⟨k, hk⟩ = a₂),
          ∏ j ∈ Finset.univ.erase ⟨k, hk⟩, q j (y j) := by
      intro a₁ a₂
      refine Finset.sum_bij (fun y _ => Function.update y ⟨k, hk⟩ a₂) ?_ ?_ ?_ ?_
      · intro y hy
        obtain ⟨hfib, _⟩ := Finset.mem_filter.mp hy
        have htag : exposureTag k y = exposureTag k x := mem_fiber_iff.mp hfib
        refine Finset.mem_filter.mpr ⟨mem_fiber_iff.mpr ?_, by simp⟩
        funext j
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk; simp [exposureTag]
        · simpa [exposureTag, Function.update_of_ne hjk] using congr_fun htag j
      · intro y₁ hy₁ y₂ hy₂ heq
        funext j
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk; rw [(Finset.mem_filter.mp hy₁).2, (Finset.mem_filter.mp hy₂).2]
        · simpa [Function.update_of_ne hjk] using congr_fun heq j
      · intro y hy
        refine ⟨Function.update y ⟨k, hk⟩ a₁, ?_, by
          dsimp only
          rw [Function.update_idem, Function.update_eq_self_iff.mpr (Finset.mem_filter.mp hy).2.symm]⟩
        obtain ⟨hfib, _⟩ := Finset.mem_filter.mp hy
        have htag : exposureTag k y = exposureTag k x := mem_fiber_iff.mp hfib
        refine Finset.mem_filter.mpr ⟨mem_fiber_iff.mpr ?_, by simp⟩
        funext j
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk; simp [exposureTag]
        · simpa [exposureTag, Function.update_of_ne hjk] using congr_fun htag j
      · intro y _
        dsimp only
        exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsplit (margExp q f (k + 1))]
    have hconst_val : ∀ (a : A) (y : Fin n → A),
        y ∈ (fiber (exposureTag (n := n) (A := A)) k x).filter (fun y => y ⟨k, hk⟩ = a) →
        margExp q f (k + 1) y = margExp q f (k + 1) (Function.update x ⟨k, hk⟩ a) := by
      intro a y hy
      obtain ⟨hfib, hya⟩ := Finset.mem_filter.mp hy
      have htag : exposureTag k y = exposureTag k x := mem_fiber_iff.mp hfib
      refine margExp_adapted q f (k + 1) y (Function.update x ⟨k, hk⟩ a) ?_
      funext j
      simp only [exposureTag]
      split_ifs with hlt
      · by_cases hjk : j = ⟨k, hk⟩
        · subst hjk; simp [hya]
        · have hjlt : j.val < k := by
            have : j.val ≠ k := fun h => hjk (Fin.ext h); omega
          have := congr_fun htag j
          simp [exposureTag, hjlt] at this
          simp [Function.update_of_ne hjk, this]
      · rfl
    have hL : ∑ a : A, ∑ y ∈ (fiber (exposureTag (n := n) (A := A)) k x).filter (fun y => y ⟨k, hk⟩ = a),
          prodWeight q y * margExp q f (k + 1) y =
        ∑ a : A, (∑ y ∈ (fiber (exposureTag (n := n) (A := A)) k x).filter (fun y => y ⟨k, hk⟩ = a),
          prodWeight q y) * margExp q f (k + 1) (Function.update x ⟨k, hk⟩ a) :=
      Finset.sum_congr rfl fun a _ => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y hy => by rw [hconst_val a y hy]
    rw [hL]
    set C := ∑ y ∈ (fiber (exposureTag (n := n) (A := A)) k x).filter (fun y => y ⟨k, hk⟩ = x ⟨k, hk⟩),
      ∏ j ∈ Finset.univ.erase ⟨k, hk⟩, q j (y j)
    have hL2 : ∑ a : A, (∑ y ∈ (fiber (exposureTag (n := n) (A := A)) k x).filter (fun y => y ⟨k, hk⟩ = a),
          prodWeight q y) * margExp q f (k + 1) (Function.update x ⟨k, hk⟩ a) =
        C * margExp q f k x := by
      rw [margExp_step q f hk x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hsub_sum a, hindep a (x ⟨k, hk⟩)]; ring
    have hP_eq : ∑ y ∈ fiber (exposureTag (n := n) (A := A)) k x, prodWeight q y = C := by
      have := hsplit (fun _ => 1)
      simp only [mul_one] at this
      rw [this]
      calc ∑ a : A, ∑ y ∈ (fiber (exposureTag (n := n) (A := A)) k x).filter (fun y => y ⟨k, hk⟩ = a),
              prodWeight q y
          = ∑ a : A, q ⟨k, hk⟩ a * C :=
              Finset.sum_congr rfl fun a _ => by rw [hsub_sum a, hindep a (x ⟨k, hk⟩)]
        _ = (∑ a : A, q ⟨k, hk⟩ a) * C := (Finset.sum_mul _ _ _).symm
        _ = C := by rw [hqsum, one_mul]
    rw [hL2, hP_eq]
  unfold condExp; rw [hnum, mul_div_cancel_left₀ _ hP]

private lemma hazuma_core {Ω α : Type*} [Fintype Ω] {p : Ω → ℝ} {tag : ℕ → Ω → α} {T : ℕ}
    (M : ℕ → Ω → ℝ) (a b : ℕ → Ω → ℝ) (c : ℕ → ℝ) (ε : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1) (href : Refines tag)
    (had : ∀ t ≤ T, Adapted tag t (M t))
    (hcond : ∀ t < T, ∀ ω, ∑ ω' ∈ fiber tag t ω, p ω' ≠ 0 → condExp p tag t (M (t + 1)) ω = M t ω)
    (hab : ∀ t < T, Adapted tag t (a t) ∧ Adapted tag t (b t))
    (hbd : ∀ t < T, ∀ ω, a t ω ≤ M (t + 1) ω - M t ω ∧ M (t + 1) ω - M t ω ≤ b t ω)
    (hc : ∀ t < T, 0 ≤ c t ∧ ∀ ω, b t ω - a t ω ≤ c t)
    (hε : 0 ≤ ε) (hVpos : 0 < ∑ t ∈ Finset.range T, (c t) ^ 2) :
    fProb p (fun ω => ε ≤ M T ω - M 0 ω) ≤
      Real.exp (-2 * ε ^ 2 / ∑ t ∈ Finset.range T, (c t) ^ 2) := by
  have hmgf : ∀ η : ℝ, ∀ k ≤ T,
      fExp p (fun ω => Real.exp (η * (M k ω - M 0 ω))) ≤
        Real.exp (η ^ 2 * (∑ t ∈ Finset.range k, (c t) ^ 2) / 8) := by
    intro η k
    induction k with
    | zero => intro _; simp [fExp, hpsum]
    | succ k ih =>
      intro hk
      have hklt : k < T := Nat.lt_of_succ_le hk
      have hDmean : ∀ ω, condExp p tag k (fun ω' => M (k + 1) ω' - M k ω') ω = 0 := by
        intro ω
        by_cases hP : ∑ ω' ∈ fiber tag k ω, p ω' = 0
        · simp [condExp, hP]
        · unfold condExp
          have : ∑ ω' ∈ fiber tag k ω, p ω' * (M (k + 1) ω' - M k ω') =
              (∑ ω' ∈ fiber tag k ω, p ω' * M (k + 1) ω') -
              (∑ ω' ∈ fiber tag k ω, p ω' * M k ω') := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
          rw [this, sub_div]
          change condExp p tag k (M (k + 1)) ω - condExp p tag k (M k) ω = 0
          rw [hcond k hklt ω hP, condExp_of_adapted tag k (had k (le_of_lt hklt)) ω hP, sub_self]
      have hstep_mgf : ∀ ω,
          condExp p tag k (fun ω' => Real.exp (η * (M (k + 1) ω' - M k ω'))) ω ≤
            Real.exp (η ^ 2 * (c k) ^ 2 / 8) :=
        condExp_exp_hoeffding_adapted hp tag k (hab k hklt).1 (hab k hklt).2
          hDmean (hbd k hklt) (hc k hklt).2 (hc k hklt).1 η
      have hYad : Adapted tag k (fun ω => Real.exp (η * (M k ω - M 0 ω))) := fun ω₁ ω₂ h => by
        dsimp only
        rw [had k (le_of_lt hklt) ω₁ ω₂ h,
          adapted_of_le href (Nat.zero_le k) (had 0 (Nat.zero_le T)) ω₁ ω₂ h]
      calc fExp p (fun ω => Real.exp (η * (M (k + 1) ω - M 0 ω)))
          = fExp p (fun ω => Real.exp (η * (M k ω - M 0 ω)) *
              Real.exp (η * (M (k + 1) ω - M k ω))) := by
              unfold fExp; refine Finset.sum_congr rfl fun ω _ => ?_
              dsimp only; rw [← Real.exp_add]; congr 2; ring
        _ = fExp p (fun ω => Real.exp (η * (M k ω - M 0 ω)) *
              condExp p tag k (fun ω' => Real.exp (η * (M (k + 1) ω' - M k ω'))) ω) :=
              tower_mul hp tag k hYad _
        _ ≤ fExp p (fun ω => Real.exp (η * (M k ω - M 0 ω)) *
              Real.exp (η ^ 2 * (c k) ^ 2 / 8)) :=
              Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hstep_mgf ω) (le_of_lt (Real.exp_pos _))) (hp ω)
        _ = Real.exp (η ^ 2 * (c k) ^ 2 / 8) *
              fExp p (fun ω => Real.exp (η * (M k ω - M 0 ω))) := by
              unfold fExp; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun ω _ => by ring
        _ ≤ Real.exp (η ^ 2 * (c k) ^ 2 / 8) *
              Real.exp (η ^ 2 * (∑ t ∈ Finset.range k, (c t) ^ 2) / 8) :=
              mul_le_mul_of_nonneg_left (ih (le_of_lt hklt)) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (η ^ 2 * (∑ t ∈ Finset.range (k + 1), (c t) ^ 2) / 8) := by
              rw [← Real.exp_add, Finset.sum_range_succ]; congr 1; ring
  set V := ∑ t ∈ Finset.range T, (c t) ^ 2
  set η := 4 * ε / V
  have hη_nn : 0 ≤ η := div_nonneg (by linarith) (le_of_lt hVpos)
  calc fProb p (fun ω => ε ≤ M T ω - M 0 ω)
      ≤ Real.exp (-η * ε) * fExp p (fun ω => Real.exp (η * (M T ω - M 0 ω))) :=
          markov_exp hp _ hη_nn
    _ ≤ Real.exp (-η * ε) * Real.exp (η ^ 2 * V / 8) :=
          mul_le_mul_of_nonneg_left (hmgf η T (le_refl T)) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-2 * ε ^ 2 / V) := by
          rw [← Real.exp_add]; congr 1; simp only [η]; field_simp [ne_of_gt hVpos]; ring

/-- **Theorem 2 (`azuma_bernstein_and_mcdiarmid`)**:
1. **Azuma–Hoeffding** (with `ℱ_t`-adapted difference intervals `[a_t, b_t]` of width `≤ c_t`,
   reusing `D40.hoeffding_cgf_le`): `P(M_T - M_0 ≥ ε) ≤ exp(-2 ε² / ∑_{t < T} c_t²)`.
2. **Freedman / Bernstein** martingale inequality (`d_t ≤ K`, `condExp_t(d_t²) ≤ v_t`, `∑ v_t ≤ V`):
   `P(M_T - M_0 ≥ ε) ≤ exp(-ε² / (2 (V + K ε / 3)))`.
3. **McDiarmid's Bounded-Differences Inequality** on ANY finite product space `Fin n → A`
   (closing `M-10`'s gap!): `P(f(X) - 𝔼[f(X)] ≥ ε) ≤ exp(-2 ε² / ∑_{i : Fin n} c_i²)`. -/
theorem azuma_bernstein_and_mcdiarmid :
    (∀ {Ω α : Type*} [Fintype Ω] {p : Ω → ℝ} {tag : ℕ → Ω → α} {T : ℕ}
      (M : ℕ → Ω → ℝ) (a b : ℕ → Ω → ℝ) (c : ℕ → ℝ) (ε : ℝ),
      (∀ ω, 0 ≤ p ω) → (∑ ω, p ω = 1) → Refines tag →
      IsMartingale p tag T M →
      (∀ t < T, Adapted tag t (a t) ∧ Adapted tag t (b t)) →
      (∀ t < T, ∀ ω, a t ω ≤ M (t + 1) ω - M t ω ∧ M (t + 1) ω - M t ω ≤ b t ω) →
      (∀ t < T, 0 ≤ c t ∧ ∀ ω, b t ω - a t ω ≤ c t) →
      0 ≤ ε → 0 < ∑ t ∈ Finset.range T, (c t) ^ 2 →
      fProb p (fun ω => ε ≤ M T ω - M 0 ω) ≤
        Real.exp (-2 * ε ^ 2 / ∑ t ∈ Finset.range T, (c t) ^ 2)) ∧
    (∀ {Ω α : Type*} [Fintype Ω] {p : Ω → ℝ} {tag : ℕ → Ω → α} {T : ℕ}
      (M : ℕ → Ω → ℝ) (v : ℕ → ℝ) (K V ε : ℝ),
      (∀ ω, 0 ≤ p ω) → (∑ ω, p ω = 1) → Refines tag →
      IsMartingale p tag T M →
      0 < K → 0 < V → 0 ≤ ε →
      (∀ t < T, ∀ ω, M (t + 1) ω - M t ω ≤ K) →
      (∀ t < T, 0 ≤ v t ∧ ∀ ω, condExp p tag t (fun ω' => (M (t + 1) ω' - M t ω') ^ 2) ω ≤ v t) →
      ∑ t ∈ Finset.range T, v t ≤ V →
      fProb p (fun ω => ε ≤ M T ω - M 0 ω) ≤
        Real.exp (-(ε ^ 2) / (2 * (V + K * ε / 3)))) ∧
    (∀ {n : ℕ} {A : Type*} [Fintype A] (q : Fin n → A → ℝ) (f : (Fin n → A) → ℝ)
      (c : Fin n → ℝ) (ε : ℝ),
      (∀ i a, 0 ≤ q i a) → (∀ i, ∑ a : A, q i a = 1) →
      (∀ i, 0 ≤ c i) →
      (∀ (i : Fin n) (x : Fin n → A) (a : A),
        |f x - f (Function.update x i a)| ≤ c i) →
      0 ≤ ε → 0 < ∑ i : Fin n, (c i) ^ 2 →
      fProb (prodWeight q) (fun x => ε ≤ f x - fExp (prodWeight q) f) ≤
        Real.exp (-2 * ε ^ 2 / ∑ i : Fin n, (c i) ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  -- 1. Adapted Azuma–Hoeffding
  · intro Ω α _ p tag T M a b c ε hp hpsum href hM hab hbd hc hε hVpos
    exact hazuma_core M a b c ε hp hpsum href hM.1 (fun t ht ω _ => hM.2 t ht ω) hab hbd hc hε hVpos
  -- 2. Freedman / Bernstein martingale inequality
  · intro Ω α _ p tag T M v K V ε hp hpsum href hM hK hV hε hbd hv hVsum
    set den := V + K * ε / 3
    have hden_pos : 0 < den := by positivity
    set η := ε / den
    have hη_nn : 0 ≤ η := div_nonneg hε (le_of_lt hden_pos)
    have hηK_lt3 : η * K < 3 := by
      simp only [η]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      dsimp only [den]; linarith
    have h1m_pos : 0 < 1 - η * K / 3 := by linarith
    have hmgf : ∀ k ≤ T,
        fExp p (fun ω => Real.exp (η * (M k ω - M 0 ω))) ≤
          Real.exp (η ^ 2 * (∑ t ∈ Finset.range k, v t) / (2 * (1 - η * K / 3))) := by
      intro k
      induction k with
      | zero => intro _; simp [fExp, hpsum]
      | succ k ih =>
        intro hk
        have hklt : k < T := Nat.lt_of_succ_le hk
        have hstep_mgf : ∀ ω,
            condExp p tag k (fun ω' => Real.exp (η * (M (k + 1) ω' - M k ω'))) ω ≤
              Real.exp (η ^ 2 * v k / (2 * (1 - η * K / 3))) := by
          intro ω
          by_cases hP : ∑ ω' ∈ fiber tag k ω, p ω' = 0
          · simp [condExp, hP]; exact le_of_lt (Real.exp_pos _)
          · have hpt : ∀ ω', Real.exp (η * (M (k + 1) ω' - M k ω')) ≤
                1 + η * (M (k + 1) ω' - M k ω') +
                (η ^ 2 / (2 * (1 - η * K / 3))) * (M (k + 1) ω' - M k ω') ^ 2 := by
              intro ω'
              set d := M (k + 1) ω' - M k ω'
              have hx_le : η * d ≤ η * K := mul_le_mul_of_nonneg_left (hbd k hklt ω') hη_nn
              have h1 := exp_le_bernstein (lt_of_le_of_lt hx_le hηK_lt3)
              have h2 : (η * d) ^ 2 / (2 * (1 - η * d / 3)) ≤
                  (η ^ 2 / (2 * (1 - η * K / 3))) * d ^ 2 := by
                rw [mul_pow, show (η ^ 2 / (2 * (1 - η * K / 3))) * d ^ 2 =
                  η ^ 2 * d ^ 2 / (2 * (1 - η * K / 3)) by ring]
                exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
              linarith
            have hD0 : condExp p tag k (fun ω' => M (k + 1) ω' - M k ω') ω = 0 := by
              unfold condExp
              have : ∑ ω' ∈ fiber tag k ω, p ω' * (M (k + 1) ω' - M k ω') =
                  (∑ ω' ∈ fiber tag k ω, p ω' * M (k + 1) ω') -
                  (∑ ω' ∈ fiber tag k ω, p ω' * M k ω') := by
                simp_rw [mul_sub, Finset.sum_sub_distrib]
              rw [this, sub_div]
              change condExp p tag k (M (k + 1)) ω - condExp p tag k (M k) ω = 0
              rw [hM.2 k hklt ω, condExp_of_adapted tag k (hM.1 k (le_of_lt hklt)) ω hP, sub_self]
            have hlin : condExp p tag k
                (fun ω' => 1 + η * (M (k + 1) ω' - M k ω') +
                  (η ^ 2 / (2 * (1 - η * K / 3))) * (M (k + 1) ω' - M k ω') ^ 2) ω =
                1 + η * condExp p tag k (fun ω' => M (k + 1) ω' - M k ω') ω +
                (η ^ 2 / (2 * (1 - η * K / 3))) *
                  condExp p tag k (fun ω' => (M (k + 1) ω' - M k ω') ^ 2) ω := by
              unfold condExp
              simp_rw [mul_add, Finset.sum_add_distrib, add_div, mul_one, ← mul_assoc,
                mul_comm (p _) η, mul_comm (p _) (η ^ 2 / (2 * (1 - η * K / 3))),
                mul_assoc, ← Finset.mul_sum, mul_div_assoc]
              rw [div_self hP]
            calc condExp p tag k (fun ω' => Real.exp (η * (M (k + 1) ω' - M k ω'))) ω
                ≤ condExp p tag k
                    (fun ω' => 1 + η * (M (k + 1) ω' - M k ω') +
                      (η ^ 2 / (2 * (1 - η * K / 3))) * (M (k + 1) ω' - M k ω') ^ 2) ω :=
                    condExp_mono hp tag k hpt ω
              _ = 1 + (η ^ 2 / (2 * (1 - η * K / 3))) *
                    condExp p tag k (fun ω' => (M (k + 1) ω' - M k ω') ^ 2) ω := by
                    rw [hlin, hD0, mul_zero, add_zero]
              _ ≤ 1 + (η ^ 2 / (2 * (1 - η * K / 3))) * v k := by
                    have := mul_le_mul_of_nonneg_left ((hv k hklt).2 ω)
                      (show 0 ≤ η ^ 2 / (2 * (1 - η * K / 3)) by positivity)
                    linarith
              _ ≤ Real.exp (η ^ 2 * v k / (2 * (1 - η * K / 3))) := by
                    rw [show (η ^ 2 / (2 * (1 - η * K / 3))) * v k =
                      η ^ 2 * v k / (2 * (1 - η * K / 3)) by ring, add_comm]
                    exact Real.add_one_le_exp _
        have hYad : Adapted tag k (fun ω => Real.exp (η * (M k ω - M 0 ω))) := fun ω₁ ω₂ h => by
          dsimp only
          rw [hM.1 k (le_of_lt hklt) ω₁ ω₂ h,
            adapted_of_le href (Nat.zero_le k) (hM.1 0 (Nat.zero_le T)) ω₁ ω₂ h]
        calc fExp p (fun ω => Real.exp (η * (M (k + 1) ω - M 0 ω)))
            = fExp p (fun ω => Real.exp (η * (M k ω - M 0 ω)) *
                Real.exp (η * (M (k + 1) ω - M k ω))) := by
                unfold fExp; refine Finset.sum_congr rfl fun ω _ => ?_
                dsimp only; rw [← Real.exp_add]; congr 2; ring
          _ = fExp p (fun ω => Real.exp (η * (M k ω - M 0 ω)) *
                condExp p tag k (fun ω' => Real.exp (η * (M (k + 1) ω' - M k ω'))) ω) :=
                tower_mul hp tag k hYad _
          _ ≤ fExp p (fun ω => Real.exp (η * (M k ω - M 0 ω)) *
                Real.exp (η ^ 2 * v k / (2 * (1 - η * K / 3)))) :=
                Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hstep_mgf ω) (le_of_lt (Real.exp_pos _))) (hp ω)
          _ = Real.exp (η ^ 2 * v k / (2 * (1 - η * K / 3))) *
                fExp p (fun ω => Real.exp (η * (M k ω - M 0 ω))) := by
                unfold fExp; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun ω _ => by ring
          _ ≤ Real.exp (η ^ 2 * v k / (2 * (1 - η * K / 3))) *
                Real.exp (η ^ 2 * (∑ t ∈ Finset.range k, v t) / (2 * (1 - η * K / 3))) :=
                mul_le_mul_of_nonneg_left (ih (le_of_lt hklt)) (le_of_lt (Real.exp_pos _))
          _ = Real.exp (η ^ 2 * (∑ t ∈ Finset.range (k + 1), v t) / (2 * (1 - η * K / 3))) := by
                rw [← Real.exp_add, Finset.sum_range_succ]; congr 1; ring
    have hVle : η ^ 2 * (∑ t ∈ Finset.range T, v t) / (2 * (1 - η * K / 3)) ≤
        η ^ 2 * V / (2 * (1 - η * K / 3)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hVsum (sq_nonneg η)) (by positivity)
    calc fProb p (fun ω => ε ≤ M T ω - M 0 ω)
        ≤ Real.exp (-η * ε) * fExp p (fun ω => Real.exp (η * (M T ω - M 0 ω))) :=
            markov_exp hp _ hη_nn
      _ ≤ Real.exp (-η * ε) * Real.exp (η ^ 2 * V / (2 * (1 - η * K / 3))) :=
            mul_le_mul_of_nonneg_left (le_trans (hmgf T (le_refl T)) (Real.exp_le_exp.mpr hVle))
              (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(ε ^ 2) / (2 * (V + K * ε / 3))) := by
            rw [← Real.exp_add]; congr 1
            have h1meq : 1 - η * K / 3 = V / den := by
              simp only [η]; field_simp [ne_of_gt hden_pos]; dsimp only [den]; ring
            rw [h1meq]; simp only [η]
            field_simp [ne_of_gt hden_pos, ne_of_gt hV]; ring
  -- 3. McDiarmid's bounded-differences inequality
  · intro n A _ q f c ε hqnn hqsum hcnn hdiff hε hVpos
    classical
    have hAne : (Finset.univ : Finset A).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : 0 < n := by
        by_contra hn; push_neg at hn; have : n = 0 := by omega
        subst this; simp at hVpos
      have := hqsum ⟨0, h0⟩
      rw [hempty, Finset.sum_empty] at this; norm_num at this
    have hp_nn : ∀ x : Fin n → A, 0 ≤ prodWeight q x := fun x =>
      Finset.prod_nonneg fun i _ => hqnn i (x i)
    have hp_sum : ∑ x : Fin n → A, prodWeight q x = 1 := by
      unfold prodWeight
      simpa [hqsum] using (Fintype.prod_sum q).symm
    let M : ℕ → (Fin n → A) → ℝ := margExp q f
    let aFn : ℕ → (Fin n → A) → ℝ := fun t x =>
      if h : t < n then
        Finset.univ.inf' hAne (fun a => M (t + 1) (Function.update x ⟨t, h⟩ a)) - M t x
      else 0
    let bFn : ℕ → (Fin n → A) → ℝ := fun t x =>
      if h : t < n then
        Finset.univ.sup' hAne (fun a => M (t + 1) (Function.update x ⟨t, h⟩ a)) - M t x
      else 0
    let cNat : ℕ → ℝ := fun t => if h : t < n then c ⟨t, h⟩ else 0
    have hMn : ∀ x, M n x = f x := fun x => congr_fun (margExp_of_ge q f (le_refl n)) x
    have hM0 : ∀ x, M 0 x = fExp (prodWeight q) f := fun x => margExp_zero_eq_fExp q f x
    have hsum_eq : ∑ t ∈ Finset.range n, (cNat t) ^ 2 = ∑ i : Fin n, (c i) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => by simp [cNat, i.isLt]
    have hbd_M : ∀ k ≤ n, ∀ (i : Fin n) (x : Fin n → A) (a : A),
        |M k x - M k (Function.update x i a)| ≤ c i :=
      margExp_bounded_diff q f c hqnn hqsum hdiff
    have haz := hazuma_core M aFn bFn cNat ε hp_nn hp_sum exposureTag_refines
      (fun t _ => margExp_adapted q f t)
      (fun t ht x hP => margExp_condExp_eq q hqsum f ht x hP)
      (fun t ht => ⟨fun x₁ x₂ htag => by
          simp only [aFn, dif_pos ht]
          congr 1
          · refine Finset.inf'_congr hAne rfl fun a _ => margExp_adapted q f (t + 1) _ _ ?_
            funext j; simp only [exposureTag]
            split_ifs with hlt
            · by_cases hjt : j = ⟨t, ht⟩
              · subst hjt; simp
              · have hjlt : j.val < t := by have : j.val ≠ t := fun h => hjt (Fin.ext h); omega
                have := congr_fun htag j; simp [exposureTag, hjlt] at this
                simp [Function.update_of_ne hjt, this]
            · rfl
          · exact margExp_adapted q f t x₁ x₂ htag,
        fun x₁ x₂ htag => by
          simp only [bFn, dif_pos ht]
          congr 1
          · refine Finset.sup'_congr hAne rfl fun a _ => margExp_adapted q f (t + 1) _ _ ?_
            funext j; simp only [exposureTag]
            split_ifs with hlt
            · by_cases hjt : j = ⟨t, ht⟩
              · subst hjt; simp
              · have hjlt : j.val < t := by have : j.val ≠ t := fun h => hjt (Fin.ext h); omega
                have := congr_fun htag j; simp [exposureTag, hjlt] at this
                simp [Function.update_of_ne hjt, this]
            · rfl
          · exact margExp_adapted q f t x₁ x₂ htag⟩)
      (fun t ht x => by
        simp only [aFn, bFn, dif_pos ht]
        have hx_upd : Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩) = x := Function.update_eq_self _ _
        constructor
        · have h := Finset.inf'_le (fun a => M (t + 1) (Function.update x ⟨t, ht⟩ a))
            (Finset.mem_univ (x ⟨t, ht⟩))
          rw [hx_upd] at h; linarith
        · have h := Finset.le_sup' (fun a => M (t + 1) (Function.update x ⟨t, ht⟩ a))
            (Finset.mem_univ (x ⟨t, ht⟩))
          rw [hx_upd] at h; linarith)
      (fun t ht => ⟨by simp [cNat, ht, hcnn], fun x => by
        simp only [aFn, bFn, cNat, dif_pos ht]
        obtain ⟨a_lo, _, ha_lo⟩ := Finset.exists_mem_eq_inf' hAne
          (fun a => M (t + 1) (Function.update x ⟨t, ht⟩ a))
        obtain ⟨a_hi, _, ha_hi⟩ := Finset.exists_mem_eq_sup' hAne
          (fun a => M (t + 1) (Function.update x ⟨t, ht⟩ a))
        rw [ha_lo, ha_hi]
        have h := hbd_M (t + 1) (Nat.succ_le_of_lt ht) ⟨t, ht⟩
          (Function.update x ⟨t, ht⟩ a_hi) a_lo
        rw [Function.update_idem] at h
        linarith [(abs_le.mp h).2]⟩)
      hε (by rwa [hsum_eq])
    rw [hsum_eq] at haz
    have heq_ev : fProb (prodWeight q) (fun x => ε ≤ f x - fExp (prodWeight q) f) =
        fProb (prodWeight q) (fun x => ε ≤ M n x - M 0 x) := by
      unfold fProb; refine Finset.sum_congr rfl fun x _ => by simp [hMn x, hM0 x]
    rwa [heq_ev]

/-! ### 3. Wald's First & Second Identities & Kelly Log-Optimal `e`-Process -/

/-- Kelly single-bet expected log-growth on Bernoulli(`p`) with `±1` outcome:
`g_p(λ) = p log(1 + λ) + (1 - p) log(1 - λ)`. -/
noncomputable def kellyLogGrowth (p lam : ℝ) : ℝ :=
  p * Real.log (1 + lam) + (1 - p) * Real.log (1 - lam)

/-- Optional stopping for martingales requiring conditional identity only on positive-mass fibers. -/
private lemma martingale_ost_pos_fiber {Ω α : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {tag : ℕ → Ω → α} {T : ℕ}
    (M : ℕ → Ω → ℝ) (τ : Ω → ℕ)
    (hτ : IsStoppingTime tag T τ)
    (hcond : ∀ t < T, ∀ ω, ∑ ω' ∈ fiber tag t ω, p ω' ≠ 0 → condExp p tag t (M (t + 1)) ω = M t ω) :
    fExp p (fun ω => M (τ ω) ω) = fExp p (M 0) := by
  have hdiff : fExp p (fun ω => M (τ ω) ω) - fExp p (M 0) =
      ∑ t ∈ Finset.range T,
        fExp p (fun ω => (if t < τ ω then (1 : ℝ) else 0) * (M (t + 1) ω - M t ω)) := by
    unfold fExp
    rw [← Finset.sum_sub_distrib]
    calc ∑ ω : Ω, (p ω * M (τ ω) ω - p ω * M 0 ω)
        = ∑ ω : Ω, p ω * ∑ t ∈ Finset.range T,
            (if t < τ ω then (1 : ℝ) else 0) * (M (t + 1) ω - M t ω) := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [← mul_sub, stopped_telescope M T τ hτ.1 ω]
            congr 1; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
      _ = ∑ t ∈ Finset.range T, ∑ ω : Ω,
            p ω * ((if t < τ ω then (1 : ℝ) else 0) * (M (t + 1) ω - M t ω)) := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have hzero : ∑ t ∈ Finset.range T,
      fExp p (fun ω => (if t < τ ω then (1 : ℝ) else 0) * (M (t + 1) ω - M t ω)) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have htlt : t < T := Finset.mem_range.mp ht
    have hYad : Adapted tag t (fun ω => if t < τ ω then (1 : ℝ) else 0) := by
      intro ω₁ ω₂ htag
      have hiff := hτ.2 t (le_of_lt htlt) ω₁ ω₂ htag
      have : t < τ ω₁ ↔ t < τ ω₂ := by omega
      simp [this]
    have htower := tower_mul hp tag t hYad (M (t + 1))
    unfold fExp at htower ⊢
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hrep : ∑ ω : Ω, p ω * ((if t < τ ω then (1 : ℝ) else 0) * condExp p tag t (M (t + 1)) ω) =
        ∑ ω : Ω, p ω * ((if t < τ ω then (1 : ℝ) else 0) * M t ω) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hpω : p ω = 0
      · simp [hpω]
      · have hPne : ∑ ω' ∈ fiber tag t ω, p ω' ≠ 0 := by
          have hpos : 0 < p ω := lt_of_le_of_ne (hp ω) (Ne.symm hpω)
          have hmem : ω ∈ fiber tag t ω := by classical simp [fiber]
          exact ne_of_gt (lt_of_lt_of_le hpos (Finset.single_le_sum (f := p) (fun ω' _ => hp ω') hmem))
        rw [hcond t htlt ω hPne]
    linarith
  linarith

lemma kelly_evalue_optimal (p lam : ℝ) (hp_lo : 1 / 2 < p) (hp_hi : p < 1)
    (hlam_lo : -1 < lam) (hlam_hi : lam < 1) :
    (0 ≤ 1 + lam ∧ 0 ≤ 1 - lam ∧ (1 / 2 : ℝ) * (1 + lam) + (1 / 2 : ℝ) * (1 - lam) = 1) ∧
    (lam ≠ 2 * p - 1 → kellyLogGrowth p lam < kellyLogGrowth p (2 * p - 1)) ∧
    kellyLogGrowth p (2 * p - 1) =
      p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p)) ∧
    0 < kellyLogGrowth p (2 * p - 1) := by
  set lamStar := 2 * p - 1
  have hs_lo : -1 < lamStar := by linarith
  have hs_hi : lamStar < 1 := by linarith
  have hgd : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (kellyLogGrowth p) ((lamStar - u) / (1 - u ^ 2)) u := by
    intro u hu
    have h1p : 0 < 1 + u := by linarith [hu.1]
    have h1m : 0 < 1 - u := by linarith [hu.2]
    have hd1 : HasDerivAt (fun z => Real.log (1 + z)) (1 / (1 + u)) u :=
      ((Real.hasDerivAt_log (ne_of_gt h1p)).comp u ((hasDerivAt_id u).const_add 1)).congr_deriv
        (by field_simp [ne_of_gt h1p])
    have hd2 : HasDerivAt (fun z => Real.log (1 - z)) (-1 / (1 - u)) u :=
      ((Real.hasDerivAt_log (ne_of_gt h1m)).comp u
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))).congr_deriv
        (by field_simp [ne_of_gt h1m]; ring)
    exact ((hd1.const_mul p).add (hd2.const_mul (1 - p))).congr_deriv
      (by
        dsimp only [lamStar]
        have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
        field_simp [ne_of_gt h1p, ne_of_gt h1m, hsq]
        ring)
  have hlt_of_ne : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, u ≠ lamStar →
      kellyLogGrowth p u < kellyLogGrowth p lamStar := by
    intro u hu hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono : StrictMonoOn (kellyLogGrowth p) (Set.Icc u lamStar) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (fun z hz => (hgd z ⟨lt_of_lt_of_le hu.1 hz.1, lt_of_le_of_lt hz.2 hs_hi⟩).continuousAt.continuousWithinAt)
          (fun z hz => by
            have hz' : z ∈ Set.Ioo u lamStar := by simpa [interior_Icc] using hz
            rw [(hgd z ⟨lt_trans hu.1 hz'.1, lt_trans hz'.2 hs_hi⟩).deriv]
            exact div_pos (by linarith [hz'.2]) (by nlinarith [lt_trans hu.1 hz'.1, lt_trans hz'.2 hs_hi]))
      exact hmono ⟨le_refl u, le_of_lt hlt⟩ ⟨le_of_lt hlt, le_refl lamStar⟩ hlt
    · have hanti : StrictAntiOn (kellyLogGrowth p) (Set.Icc lamStar u) :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (fun z hz => (hgd z ⟨lt_of_lt_of_le hs_lo hz.1, lt_of_le_of_lt hz.2 hu.2⟩).continuousAt.continuousWithinAt)
          (fun z hz => by
            have hz' : z ∈ Set.Ioo lamStar u := by simpa [interior_Icc] using hz
            rw [(hgd z ⟨lt_trans hs_lo hz'.1, lt_trans hz'.2 hu.2⟩).deriv]
            exact div_neg_of_neg_of_pos (by linarith [hz'.1]) (by nlinarith [lt_trans hs_lo hz'.1, lt_trans hz'.2 hu.2]))
      exact hanti ⟨le_refl lamStar, le_of_lt hgt⟩ ⟨le_of_lt hgt, le_refl u⟩ hgt
  refine ⟨⟨by linarith, by linarith, by ring⟩, fun hne => hlt_of_ne lam ⟨hlam_lo, hlam_hi⟩ hne, ?_, ?_⟩
  · unfold kellyLogGrowth; dsimp only [lamStar]
    rw [show 1 + (2 * p - 1) = 2 * p by ring, show 1 - (2 * p - 1) = 2 * (1 - p) by ring]
  · have h0 := hlt_of_ne 0 ⟨by norm_num, by norm_num⟩ (by dsimp only [lamStar]; linarith)
    simpa [kellyLogGrowth] using h0

/-- **Theorem 3 (`wald_identities_and_kelly_evalue`)**:
1. **Wald's First & Second Identities** for bounded stopping times `τ ≤ T` and constant-mean
   `μ`, constant-variance `σ²` adapted increments:
   `𝔼[S_τ] = μ 𝔼[τ]` and `𝔼[(S_τ - μ τ)²] = σ² 𝔼[τ]`.
2. **Kelly Log-Optimal `e`-Process**:
   - Under fair null `p₀ = 1/2`, `E(λ) = 1 ± λ` is a nonnegative `e`-value (`𝔼[E] = 1`) for ALL
     `λ ∈ (-1, 1)`.
   - Under biased coin `1/2 < p < 1`, `λ* = 2p - 1 ∈ (0, 1)` is the **unique strict global
     maximizer** of `kellyLogGrowth p` on `(-1, 1)`, achieving exact growth rate
     `D_KL(p ‖ 1/2) = p log(2p) + (1-p) log(2(1-p)) > 0`! -/
theorem wald_identities_and_kelly_evalue :
    (∀ {Ω α : Type*} [Fintype Ω] {p : Ω → ℝ} {tag : ℕ → Ω → α} {T : ℕ}
      (S d : ℕ → Ω → ℝ) (τ : Ω → ℕ) (μ σSq : ℝ),
      (∀ ω, 0 ≤ p ω) → Refines tag → IsStoppingTime tag T τ →
      (∀ ω, S 0 ω = 0) →
      (∀ t < T, ∀ ω, S (t + 1) ω = S t ω + d t ω) →
      Adapted tag 0 (S 0) →
      (∀ t < T, Adapted tag (t + 1) (d t)) →
      (∀ t < T, ∀ ω, ∑ ω' ∈ fiber tag t ω, p ω' ≠ 0 → condExp p tag t (d t) ω = μ) →
      (∀ t < T, ∀ ω, ∑ ω' ∈ fiber tag t ω, p ω' ≠ 0 →
        condExp p tag t (fun ω' => (d t ω' - μ) ^ 2) ω = σSq) →
      fExp p (fun ω => S (τ ω) ω) = μ * fExp p (fun ω => (τ ω : ℝ)) ∧
      fExp p (fun ω => (S (τ ω) ω - (τ ω : ℝ) * μ) ^ 2) = σSq * fExp p (fun ω => (τ ω : ℝ))) ∧
    (∀ p lam : ℝ, 1 / 2 < p → p < 1 → -1 < lam → lam < 1 →
      (0 ≤ 1 + lam ∧ 0 ≤ 1 - lam ∧ (1 / 2 : ℝ) * (1 + lam) + (1 / 2 : ℝ) * (1 - lam) = 1) ∧
      (lam ≠ 2 * p - 1 → kellyLogGrowth p lam < kellyLogGrowth p (2 * p - 1)) ∧
      kellyLogGrowth p (2 * p - 1) =
        p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p)) ∧
      0 < kellyLogGrowth p (2 * p - 1)) := by
  refine ⟨?_, ?_⟩
  -- 1. Wald's First & Second Identities
  · intro Ω α _ p tag T S d τ μ σSq hp href hτ hS0 hSstep hS0ad hdad hmean hvar
    have hSad : ∀ t ≤ T, Adapted tag t (S t) := by
      intro t
      induction t with
      | zero => intro _; exact hS0ad
      | succ k ih =>
        intro hk ω₁ ω₂ htag
        have hklt : k < T := Nat.lt_of_succ_le hk
        rw [hSstep k hklt ω₁, hSstep k hklt ω₂,
          ih (le_of_lt hklt) ω₁ ω₂ (href k ω₁ ω₂ htag), hdad k hklt ω₁ ω₂ htag]
    let M : ℕ → Ω → ℝ := fun t ω => S t ω - (t : ℝ) * μ
    have hM_ad : ∀ t ≤ T, Adapted tag t (M t) := fun t ht ω₁ ω₂ h => by
      simp only [M, hSad t ht ω₁ ω₂ h]
    have hM_cond : ∀ t < T, ∀ ω, ∑ ω' ∈ fiber tag t ω, p ω' ≠ 0 →
        condExp p tag t (M (t + 1)) ω = M t ω := by
      intro t ht ω hP
      unfold condExp
      have : ∑ ω' ∈ fiber tag t ω, p ω' * M (t + 1) ω' =
          (∑ ω' ∈ fiber tag t ω, p ω' * (S t ω' - (t : ℝ) * μ)) +
          (∑ ω' ∈ fiber tag t ω, p ω' * d t ω') -
          (∑ ω' ∈ fiber tag t ω, p ω' * μ) := by
        simp_rw [M, hSstep t ht, Nat.cast_add, Nat.cast_one, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ω' _ => by ring
      rw [this, sub_div, add_div]
      have hc1 : (∑ ω' ∈ fiber tag t ω, p ω' * (S t ω' - (t : ℝ) * μ)) / (∑ ω' ∈ fiber tag t ω, p ω') = M t ω :=
        condExp_of_adapted tag t (hM_ad t (le_of_lt ht)) ω hP
      have hc2 : (∑ ω' ∈ fiber tag t ω, p ω' * d t ω') / (∑ ω' ∈ fiber tag t ω, p ω') = μ :=
        hmean t ht ω hP
      have hc3 : (∑ ω' ∈ fiber tag t ω, p ω' * μ) / (∑ ω' ∈ fiber tag t ω, p ω') = μ := by
        rw [← Finset.sum_mul, mul_div_cancel_left₀ _ hP]
      rw [hc1, hc2, hc3]; ring
    have h1 := martingale_ost_pos_fiber hp M τ hτ hM_cond
    have hM0 : fExp p (M 0) = 0 := by unfold fExp; simp [M, hS0]
    rw [hM0] at h1
    have hwald1 : fExp p (fun ω => S (τ ω) ω) = μ * fExp p (fun ω => (τ ω : ℝ)) := by
      unfold fExp at h1 ⊢
      simp_rw [M, mul_sub, Finset.sum_sub_distrib] at h1
      rw [Finset.mul_sum]
      have hcomm : ∑ ω : Ω, p ω * ((τ ω : ℝ) * μ) = ∑ ω : Ω, μ * (p ω * (τ ω : ℝ)) :=
        Finset.sum_congr rfl fun ω _ => by ring
      linarith
    let N : ℕ → Ω → ℝ := fun t ω => (M t ω) ^ 2 - (t : ℝ) * σSq
    have hN_cond : ∀ t < T, ∀ ω, ∑ ω' ∈ fiber tag t ω, p ω' ≠ 0 →
        condExp p tag t (N (t + 1)) ω = N t ω := by
      intro t ht ω hP
      unfold condExp
      have : ∑ ω' ∈ fiber tag t ω, p ω' * N (t + 1) ω' =
          (∑ ω' ∈ fiber tag t ω, p ω' * ((M t ω') ^ 2 - (t : ℝ) * σSq)) +
          (2 * M t ω) * (∑ ω' ∈ fiber tag t ω, p ω' * (d t ω' - μ)) +
          (∑ ω' ∈ fiber tag t ω, p ω' * (d t ω' - μ) ^ 2) -
          (∑ ω' ∈ fiber tag t ω, p ω' * σSq) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω' hω' => ?_
        classical
        have hMeq : M t ω' = M t ω := hM_ad t (le_of_lt ht) ω' ω (Finset.mem_filter.mp hω').2
        simp only [N, M, hSstep t ht, Nat.cast_add, Nat.cast_one] at hMeq ⊢
        rw [← hMeq]; ring
      rw [this, sub_div, add_div, add_div]
      have hc1 : (∑ ω' ∈ fiber tag t ω, p ω' * ((M t ω') ^ 2 - (t : ℝ) * σSq)) /
          (∑ ω' ∈ fiber tag t ω, p ω') = N t ω :=
        condExp_of_adapted tag t (fun ω₁ ω₂ h => by simp only [hM_ad t (le_of_lt ht) ω₁ ω₂ h]) ω hP
      have hc2 : (∑ ω' ∈ fiber tag t ω, p ω' * (d t ω' - μ)) / (∑ ω' ∈ fiber tag t ω, p ω') = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div]
        rw [show (∑ ω' ∈ fiber tag t ω, p ω' * d t ω') / (∑ ω' ∈ fiber tag t ω, p ω') = μ from
          hmean t ht ω hP, ← Finset.sum_mul, mul_div_cancel_left₀ _ hP, sub_self]
      have hc3 : (∑ ω' ∈ fiber tag t ω, p ω' * (d t ω' - μ) ^ 2) / (∑ ω' ∈ fiber tag t ω, p ω') = σSq :=
        hvar t ht ω hP
      have hc4 : (∑ ω' ∈ fiber tag t ω, p ω' * σSq) / (∑ ω' ∈ fiber tag t ω, p ω') = σSq := by
        rw [← Finset.sum_mul, mul_div_cancel_left₀ _ hP]
      rw [hc1, mul_div_assoc, hc2, mul_zero, hc3, hc4]; ring
    have h2 := martingale_ost_pos_fiber hp N τ hτ hN_cond
    have hN0 : fExp p (N 0) = 0 := by unfold fExp; simp [N, M, hS0]
    rw [hN0] at h2
    refine ⟨hwald1, ?_⟩
    unfold fExp at h2 ⊢
    simp_rw [N, M, mul_sub, Finset.sum_sub_distrib] at h2
    rw [Finset.mul_sum]
    have hcomm : ∑ ω : Ω, p ω * ((τ ω : ℝ) * σSq) = ∑ ω : Ω, σSq * (p ω * (τ ω : ℝ)) :=
      Finset.sum_congr rfl fun ω _ => by ring
    linarith
  -- 2. Kelly log-optimal e-value
  · exact fun p lam hp_lo hp_hi hlam_lo hlam_hi =>
      kelly_evalue_optimal p lam hp_lo hp_hi hlam_lo hlam_hi

/-! ### 4. Concrete Witnesses (`martingale_concentration_m48_witness`) -/

/-- **Theorem 4 (`martingale_concentration_m48_witness`)**:
1. 2-step fair-coin doubling martingale (`1 → {2, 0} → {4, 0}`): exact Ville tightness
   `P(max_{t ≤ 2} M_t ≥ 2) = 1/2` vs. fixed-`T = 2` `P(M_2 ≥ 2) = 1/4` (`2×` p-hacking gap!),
   and Doob `L²` check `𝔼[(max M_t)²] = 11/2 ≤ 4 · 𝔼[M_2²] = 16`.
2. Bernstein vs. Hoeffding exponent separation (`p = 1/100, T = 100, ε = 5`):
   Bernstein `75/16 > 9 · (1/2)` (over `9×` sharper exponent!).
3. Kelly `e`-process at `p = 3/4`: `λ* = 1/2`, exact growth `3/4 log(3/2) + 1/4 log(1/2) > 0`. -/
theorem martingale_concentration_m48_witness :
    (let p : Fin 4 → ℝ := fun _ => 1 / 4
     let M : ℕ → Fin 4 → ℝ := fun t ω =>
       match t, ω with
       | 0, _ => 1
       | 1, 0 => 2 | 1, 1 => 2 | 1, 2 => 0 | 1, 3 => 0
       | _, 0 => 4 | _, 1 => 0 | _, 2 => 0 | _, 3 => 0
     fProb p (fun ω => ∃ t ≤ 2, (2 : ℝ) ≤ M t ω) = 1 / 2 ∧
     fProb p (fun ω => (2 : ℝ) ≤ M 2 ω) = 1 / 4 ∧
     fExp p (fun ω => ((Finset.range 3).sup' (by simp) (fun t => M t ω)) ^ 2) = 11 / 2 ∧
     4 * fExp p (fun ω => (M 2 ω) ^ 2) = 16) ∧
    ((5 : ℝ) ^ 2 / (2 * (1 + 1 * 5 / 3)) = 75 / 16 ∧
     2 * (5 : ℝ) ^ 2 / 100 = 1 / 2 ∧
     9 * (2 * (5 : ℝ) ^ 2 / 100) < (5 : ℝ) ^ 2 / (2 * (1 + 1 * 5 / 3))) ∧
    (kellyLogGrowth (3 / 4) (1 / 2) = (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) ∧
     0 < kellyLogGrowth (3 / 4) (1 / 2)) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro p M
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold fProb; rw [Fin.sum_univ_four]
      have h0 : ∃ t ≤ 2, (2 : ℝ) ≤ M t 0 := ⟨1, by norm_num, by norm_num [M]⟩
      have h1 : ∃ t ≤ 2, (2 : ℝ) ≤ M t 1 := ⟨1, by norm_num, by norm_num [M]⟩
      have h2 : ¬ ∃ t ≤ 2, (2 : ℝ) ≤ M t 2 := by
        rintro ⟨t, ht, hle⟩; interval_cases t <;> norm_num [M] at hle
      have h3 : ¬ ∃ t ≤ 2, (2 : ℝ) ≤ M t 3 := by
        rintro ⟨t, ht, hle⟩; interval_cases t <;> norm_num [M] at hle
      rw [if_pos h0, if_pos h1, if_neg h2, if_neg h3]; norm_num [p]
    · unfold fProb; rw [Fin.sum_univ_four]; norm_num [p, M]
    · unfold fExp; rw [Fin.sum_univ_four]
      dsimp only
      have hs0 : (Finset.range 3).sup' (by simp) (fun t => M t 0) = 4 :=
        le_antisymm (Finset.sup'_le _ _ fun t ht => by have := Finset.mem_range.mp ht; interval_cases t <;> norm_num [M])
          (Finset.le_sup' (fun t => M t 0) (show 2 ∈ Finset.range 3 by simp))
      have hs1 : (Finset.range 3).sup' (by simp) (fun t => M t 1) = 2 :=
        le_antisymm (Finset.sup'_le _ _ fun t ht => by have := Finset.mem_range.mp ht; interval_cases t <;> norm_num [M])
          (Finset.le_sup' (fun t => M t 1) (show 1 ∈ Finset.range 3 by simp))
      have hs2 : (Finset.range 3).sup' (by simp) (fun t => M t 2) = 1 :=
        le_antisymm (Finset.sup'_le _ _ fun t ht => by have := Finset.mem_range.mp ht; interval_cases t <;> norm_num [M])
          (Finset.le_sup' (fun t => M t 2) (show 0 ∈ Finset.range 3 by simp))
      have hs3 : (Finset.range 3).sup' (by simp) (fun t => M t 3) = 1 :=
        le_antisymm (Finset.sup'_le _ _ fun t ht => by have := Finset.mem_range.mp ht; interval_cases t <;> norm_num [M])
          (Finset.le_sup' (fun t => M t 3) (show 0 ∈ Finset.range 3 by simp))
      rw [hs0, hs1, hs2, hs3]; norm_num [p]
    · unfold fExp; rw [Fin.sum_univ_four]; norm_num [p, M]
  · have h := kelly_evalue_optimal (3 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hval : kellyLogGrowth (3 / 4) (1 / 2) =
        (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) := by
      unfold kellyLogGrowth; norm_num
    refine ⟨hval, ?_⟩
    have := h.2.2.2
    norm_num at this
    exact this

end TheoryLab.NNSubRiemannian.M48
