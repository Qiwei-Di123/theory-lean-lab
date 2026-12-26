import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A23SoftmaxJacobianSparsemaxAndRMS
import TheoryLab.NNSubRiemannian.M22LSEDualityAndEnsemble

/-!
# D23 (`D13 × D15 × D21 × D22 × A23 × O24 × M22 × M23` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`):
# Exact Discrete `Hoeffding` Lemma (via `A23` Softmax Exponential Tilting), `n`-Sample `Hoeffding–Chernoff` Concentration & `Boltzmann–Gibbs` RLHF Free-Energy Bound

Couples `A23` (`softmax_jacobian_popoviciu_bound`, `discVar`, `smaxJacApp`) and `M22` (`smaxVec`):

1. **Exact Universal Discrete `Hoeffding` Lemma (`discrete_hoeffding_lemma`)**:
   - Defines `cgfVec p v t = log (∑_i p_i exp(t v_i))` and tilted distribution
     `tiltVec p v t i = p_i exp(t v_i) / ∑_j p_j exp(t v_j) = smaxVec (log p + t • v) i`.
   - For ANY `K ≥ 1`, strictly positive `p ∈ Δ_K`, bounded `v ∈ [a, b]`, and `t : ℝ`:
     - Exact first derivative: `HasDerivAt (cgfVec p v) (∑ i, tiltVec p v t i * v i) t`;
     - Exact second derivative (reusing `A23`):
       `HasDerivAt (fun s => ∑ i, tiltVec p v s i * v i) (discVar (tiltVec p v t) v) t`
       and **`discVar (tiltVec p v t) v ≤ (b - a) ^ 2 / 4`**;
     - Universal **Hoeffding Lemma**:
       **`cgfVec p v t - t * ∑ i, p i * v i ≤ t ^ 2 * (b - a) ^ 2 / 8`** for ALL `t : ℝ`!

2. **Exact `Chernoff` Tail & `n`-Sample i.i.d. `Hoeffding` Concentration (`hoeffding_chernoff_tail_and_iid_mgf`)**:
   - For ANY `K ≥ 1`, strictly positive `p ∈ Δ_K`, `v ∈ [a, b]` with `a < b`, `μ = ∑ p_i v_i`, `ε > 0`:
     - One-sided upper & lower tails: `≤ exp(-2 ε² / (b - a)²)`;
     - Two-sided tail: **`∑_{i : ε ≤ |v_i - μ|} p_i ≤ 2 * exp(-2 ε² / (b - a)²)`**;
     - Exact `n`-sample product-law (`n ≥ 1`) MGF bound on `Fin n → Fin K`:
       `∑_x (∏_j p (x j)) * exp(t * ((∑_j v (x j)) / n - μ)) ≤ exp(t² (b - a)² / (8 n))`;
     - Exact `n`-sample two-sided **Hoeffding concentration**:
       **`∑_{x : ε ≤ |(∑ v(x_j)) / n - μ|} (∏_j p (x j)) ≤ 2 * exp(-2 * n * ε² / (b - a)²)`**!

3. **Exact `Boltzmann–Gibbs` RLHF Free-Energy Improvement Bound (`boltzmann_gibbs_free_energy_hoeffding`)**:
   - For ANY `K ≥ 1`, strictly positive `q ∈ Δ_K`, bounded reward `r ∈ [a, b]`, and `β > 0`:
     **`0 ≤ cgfVec q r β / β - ∑ i, q i * r i ∧ cgfVec q r β / β - ∑ i, q i * r i ≤ β * (b - a) ^ 2 / 8`**!

4. **Concrete Quantitative Witnesses (`hoeffding_chernoff_gibbs_d23_witness`)**:
   - Rademacher `K = 2, p = (1/2, 1/2), v = (-1, 1)` (`a = -1, b = 1`):
     - `cgfVec p v 1 = log ((e + e⁻¹) / 2) ≤ 1 / 2`;
     - Single-sample tail at `ε = 1/2`: `≤ 2 e^{-1/8}`;
     - `n = 16` sample mean tail at `ε = 1/2`: `≤ 2 e^{-2}`;
     - RLHF Gibbs free-energy gain at `β = 1`: `0 ≤ cgfVec p v 1 ≤ 1 / 2`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exact Universal Discrete `Hoeffding` Lemma (`A23 × M22`) -/

section HoeffdingLemma

/-- Cumulant generating function `ψ(t) = log (∑_i p_i exp(t v_i))`. -/
noncomputable def cgfVec {K : ℕ} (p v : Fin K → ℝ) (t : ℝ) : ℝ :=
  Real.log (∑ i : Fin K, p i * Real.exp (t * v i))

/-- Exponentially tilted distribution `p(t)_i = p_i exp(t v_i) / ∑_j p_j exp(t v_j)`. -/
noncomputable def tiltVec {K : ℕ} (p v : Fin K → ℝ) (t : ℝ) (i : Fin K) : ℝ :=
  p i * Real.exp (t * v i) / ∑ j : Fin K, p j * Real.exp (t * v j)

private lemma tiltVec_eq_smaxVec {K : ℕ} (p v : Fin K → ℝ) (hp : ∀ i, 0 < p i) (t : ℝ) :
    tiltVec p v t = smaxVec (fun j => Real.log (p j) + t * v j) := by
  funext i
  unfold tiltVec smaxVec
  have hterm : ∀ j : Fin K, Real.exp (Real.log (p j) + t * v j) = p j * Real.exp (t * v j) :=
    fun j => by rw [Real.exp_add, Real.exp_log (hp j)]
  simp_rw [hterm]

/-- **D23 Theorem 1 (Exact Universal Discrete `Hoeffding` Lemma via `A23` Softmax Tilting)**:
For ANY `K ≥ 1`, strictly positive `p ∈ Δ_K`, bounded `v ∈ [a, b]`, and `t : ℝ`:
1. `HasDerivAt (cgfVec p v) (∑ i, tiltVec p v t i * v i) t`;
2. `HasDerivAt (fun s => ∑ i, tiltVec p v s i * v i) (discVar (tiltVec p v t) v) t` and
   `discVar (tiltVec p v t) v ≤ (b - a) ^ 2 / 4`;
3. **Universal Hoeffding Lemma**:
   `cgfVec p v t - t * ∑ i, p i * v i ≤ t ^ 2 * (b - a) ^ 2 / 8`! -/
theorem discrete_hoeffding_lemma {K : ℕ} (hK : 1 ≤ K) (p v : Fin K → ℝ) (a b : ℝ)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hv : ∀ i : Fin K, a ≤ v i ∧ v i ≤ b) :
    (∀ t : ℝ, HasDerivAt (cgfVec p v) (∑ i : Fin K, tiltVec p v t i * v i) t) ∧
    (∀ t : ℝ, HasDerivAt (fun s => ∑ i : Fin K, tiltVec p v s i * v i)
      (discVar (tiltVec p v t) v) t ∧ discVar (tiltVec p v t) v ≤ (b - a) ^ 2 / 4) ∧
    (∀ t : ℝ, cgfVec p v t - t * ∑ i : Fin K, p i * v i ≤ t ^ 2 * (b - a) ^ 2 / 8) := by
  have hne : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have hZpos : ∀ t : ℝ, 0 < ∑ j : Fin K, p j * Real.exp (t * v j) := fun t =>
    Finset.sum_pos (fun j _ => mul_pos (hp j) (Real.exp_pos _)) Finset.univ_nonempty
  -- 1. First derivative of CGF
  have hpsi' : ∀ t : ℝ, HasDerivAt (cgfVec p v) (∑ i : Fin K, tiltVec p v t i * v i) t := by
    intro t
    have hsum_d : HasDerivAt (fun s : ℝ => ∑ j : Fin K, p j * Real.exp (s * v j))
        (∑ j : Fin K, p j * Real.exp (t * v j) * v j) t := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hlin : HasDerivAt (fun s : ℝ => s * v j) (v j) t := by
        simpa using (hasDerivAt_id t).mul_const (v j)
      have hexp := (Real.hasDerivAt_exp (t * v j)).comp t hlin
      convert hexp.const_mul (p j) using 1
      ring
    have hlog := (Real.hasDerivAt_log (hZpos t).ne').comp t hsum_d
    convert hlog using 1
    unfold tiltVec
    symm
    calc (∑ j : Fin K, p j * Real.exp (t * v j))⁻¹ * ∑ j : Fin K, p j * Real.exp (t * v j) * v j
        = (∑ j : Fin K, p j * Real.exp (t * v j) * v j) / ∑ j : Fin K, p j * Real.exp (t * v j) := by
          ring
      _ = ∑ j : Fin K, p j * Real.exp (t * v j) * v j / ∑ j : Fin K, p j * Real.exp (t * v j) :=
          Finset.sum_div _ _ _
      _ = ∑ j : Fin K, p j * Real.exp (t * v j) / (∑ j : Fin K, p j * Real.exp (t * v j)) * v j :=
          Finset.sum_congr rfl fun j _ => by ring
  -- 2. Second derivative & Popoviciu variance ceiling via A23
  have hpsi'' : ∀ t : ℝ, HasDerivAt (fun s => ∑ i : Fin K, tiltVec p v s i * v i)
      (discVar (tiltVec p v t) v) t ∧ discVar (tiltVec p v t) v ≤ (b - a) ^ 2 / 4 := by
    intro t
    have ha23 := softmax_jacobian_popoviciu_bound hK (fun j => Real.log (p j) + t * v j) v a b hv
    have heq_t : smaxVec (fun j => Real.log (p j) + t * v j) = tiltVec p v t :=
      (tiltVec_eq_smaxVec p v hp t).symm
    have htilt_d : ∀ i : Fin K,
        HasDerivAt (fun s : ℝ => tiltVec p v s i) (smaxJacApp (tiltVec p v t) v i) t := by
      intro i
      have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t
      have hcomp := (ha23.1 i).comp_of_eq t hshift (sub_self t).symm
      have hfun_eq : ((fun u : ℝ => smaxVec (fun j => Real.log (p j) + t * v j + u * v j) i) ∘
          (fun s : ℝ => s - t)) = fun s : ℝ => tiltVec p v s i := by
        funext s
        dsimp only [Function.comp_apply]
        rw [tiltVec_eq_smaxVec p v hp s]
        congr 1; funext j; ring
      rw [hfun_eq, heq_t, mul_one] at hcomp
      exact hcomp
    have hmean_d : HasDerivAt (fun s : ℝ => ∑ i : Fin K, tiltVec p v s i * v i)
        (∑ i : Fin K, smaxJacApp (tiltVec p v t) v i * v i) t :=
      HasDerivAt.fun_sum fun i _ => (htilt_d i).mul_const (v i)
    have hpsd_eq : ∑ i : Fin K, smaxJacApp (tiltVec p v t) v i * v i = discVar (tiltVec p v t) v := by
      have hcomm : ∑ i : Fin K, smaxJacApp (tiltVec p v t) v i * v i =
          ∑ i : Fin K, v i * smaxJacApp (tiltVec p v t) v i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm, ← heq_t]
      exact ha23.2.1.1
    have hpop : discVar (tiltVec p v t) v ≤ (b - a) ^ 2 / 4 := by
      have h := ha23.2.2.1
      rw [heq_t] at h; linarith
    exact ⟨by rwa [hpsd_eq] at hmean_d, hpop⟩
  -- 3. Double integration via MVT
  let μ := ∑ i : Fin K, p i * v i
  let g : ℝ → ℝ := fun s => cgfVec p v s - s * μ - s ^ 2 * (b - a) ^ 2 / 8
  let g' : ℝ → ℝ := fun s => (∑ i : Fin K, tiltVec p v s i * v i) - μ - s * (b - a) ^ 2 / 4
  have hg_d : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have h1 := hpsi' s
    have h2 : HasDerivAt (fun x : ℝ => x * μ) μ s := by
      simpa using (hasDerivAt_id s).mul_const μ
    have h3 : HasDerivAt (fun x : ℝ => x ^ 2 * (b - a) ^ 2 / 8) (s * (b - a) ^ 2 / 4) s := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
        simpa using (hasDerivAt_id s).pow 2
      convert (hp.mul_const ((b - a) ^ 2)).div_const 8 using 1; ring
    exact (h1.sub h2).sub h3
  have hg'_d : ∀ s : ℝ, HasDerivAt g' (discVar (tiltVec p v s) v - (b - a) ^ 2 / 4) s := by
    intro s
    have h1 := (hpsi'' s).1
    have h2 : HasDerivAt (fun x : ℝ => x * (b - a) ^ 2 / 4) ((b - a) ^ 2 / 4) s := by
      simpa using ((hasDerivAt_id s).mul_const ((b - a) ^ 2)).div_const 4
    exact (h1.sub_const μ).sub h2
  have hg'_anti : Antitone g' := by
    refine antitone_of_deriv_nonpos (fun s => (hg'_d s).differentiableAt) fun s => ?_
    rw [(hg'_d s).deriv]
    linarith [(hpsi'' s).2]
  have htilt0 : tiltVec p v 0 = p := by
    funext i; unfold tiltVec; simp [hsp]
  have hg'0 : g' 0 = 0 := by
    dsimp only [g', μ]; rw [htilt0]; ring
  have hg0 : g 0 = 0 := by
    dsimp only [g]; unfold cgfVec; simp [hsp, Real.log_one]
  refine ⟨hpsi', hpsi'', ?_⟩
  intro t
  have hgt_le : g t ≤ 0 := by
    rcases le_total 0 t with ht | ht
    · have hanti : AntitoneOn g (Set.Icc 0 t) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
          (fun s _ => (hg_d s).continuousAt.continuousWithinAt)
          (fun s _ => (hg_d s).differentiableAt.differentiableWithinAt) ?_
        intro s hs
        rw [(hg_d s).deriv]
        have hs0 : 0 ≤ s := (interior_subset hs).1
        have := hg'_anti hs0
        linarith
      rw [← hg0]
      exact hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    · have hmono : MonotoneOn g (Set.Icc t 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t 0)
          (fun s _ => (hg_d s).continuousAt.continuousWithinAt)
          (fun s _ => (hg_d s).differentiableAt.differentiableWithinAt) ?_
        intro s hs
        rw [(hg_d s).deriv]
        have hs0 : s ≤ 0 := (interior_subset hs).2
        have := hg'_anti hs0
        linarith
      rw [← hg0]
      exact hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [g, μ] at hgt_le; linarith

end HoeffdingLemma

/-! ### 2. Exact `Chernoff` Tail & `n`-Sample i.i.d. `Hoeffding` Concentration -/

section ChernoffHoeffding

/-- **D23 Theorem 2 (Exact Sub-Gaussian `Chernoff` Tail & `n`-Sample i.i.d. `Hoeffding` Concentration)**:
For ANY `K ≥ 1`, strictly positive `p ∈ Δ_K`, bounded `v ∈ [a, b]` with `a < b`, `μ = ∑ p_i v_i`,
and `ε > 0`:
1. One-sided upper tail: **`∑_{i : μ + ε ≤ v_i} p_i ≤ exp(-2 ε² / (b - a)²)`**;
2. Two-sided tail: **`∑_{i : ε ≤ |v_i - μ|} p_i ≤ 2 * exp(-2 ε² / (b - a)²)`**;
3. For ANY `n ≥ 1`, exact `n`-sample product-law MGF bound on `Fin n → Fin K`:
   **`∑_x (∏_j p (x j)) * exp(t * ((∑_j v (x j)) / n - μ)) ≤ exp(t² (b - a)² / (8 n))`**;
4. Exact `n`-sample two-sided **Hoeffding concentration**:
   **`∑_{x : ε ≤ |(∑_j v (x j)) / n - μ|} (∏_j p (x j)) ≤ 2 * exp(-2 n ε² / (b - a)²)`**! -/
theorem hoeffding_chernoff_tail_and_iid_mgf {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n)
    (p v : Fin K → ℝ) (a b ε : ℝ)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hab : a < b) (hv : ∀ i : Fin K, a ≤ v i ∧ v i ≤ b) (hε : 0 < ε) :
    let μ := ∑ i : Fin K, p i * v i
    (∑ i ∈ Finset.univ.filter (fun i : Fin K => μ + ε ≤ v i), p i ≤
      Real.exp (-2 * ε ^ 2 / (b - a) ^ 2)) ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin K => ε ≤ |v i - μ|), p i ≤
      2 * Real.exp (-2 * ε ^ 2 / (b - a) ^ 2)) ∧
    (∀ t : ℝ, ∑ x : Fin n → Fin K, (∏ j : Fin n, p (x j)) *
        Real.exp (t * ((∑ j : Fin n, v (x j)) / (n : ℝ) - μ)) ≤
      Real.exp (t ^ 2 * (b - a) ^ 2 / (8 * (n : ℝ)))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |(∑ j : Fin n, v (x j)) / (n : ℝ) - μ|),
        ∏ j : Fin n, p (x j) ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2)) := by
  intro μ
  have hne : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have hba_pos : 0 < b - a := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmgf : ∀ (u : Fin K → ℝ) (lo hi : ℝ), (∀ i, lo ≤ u i ∧ u i ≤ hi) →
      ∀ t : ℝ, ∑ i : Fin K, p i * Real.exp (t * (u i - ∑ j, p j * u j)) ≤
        Real.exp (t ^ 2 * (hi - lo) ^ 2 / 8) := by
    intro u lo hi hu t
    have hh := (discrete_hoeffding_lemma hK p u lo hi hp hsp hu).2.2 t
    have hZpos : 0 < ∑ i : Fin K, p i * Real.exp (t * u i) :=
      Finset.sum_pos (fun i _ => mul_pos (hp i) (Real.exp_pos _)) Finset.univ_nonempty
    have hexp_le : ∑ i : Fin K, p i * Real.exp (t * u i) ≤
        Real.exp (t * ∑ j, p j * u j + t ^ 2 * (hi - lo) ^ 2 / 8) := by
      have : cgfVec p u t ≤ t * ∑ j, p j * u j + t ^ 2 * (hi - lo) ^ 2 / 8 := by linarith
      calc ∑ i : Fin K, p i * Real.exp (t * u i)
          = Real.exp (cgfVec p u t) := (Real.exp_log hZpos).symm
        _ ≤ Real.exp (t * ∑ j, p j * u j + t ^ 2 * (hi - lo) ^ 2 / 8) := Real.exp_le_exp.mpr this
    have hfac : ∑ i : Fin K, p i * Real.exp (t * (u i - ∑ j, p j * u j)) =
        Real.exp (-(t * ∑ j, p j * u j)) * ∑ i : Fin K, p i * Real.exp (t * u i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show t * (u i - ∑ j, p j * u j) = -(t * ∑ j, p j * u j) + t * u i by ring, Real.exp_add]
      ring
    rw [hfac]
    calc Real.exp (-(t * ∑ j, p j * u j)) * ∑ i : Fin K, p i * Real.exp (t * u i)
        ≤ Real.exp (-(t * ∑ j, p j * u j)) *
            Real.exp (t * ∑ j, p j * u j + t ^ 2 * (hi - lo) ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * (hi - lo) ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; ring
  have hchernoff_1 : ∀ (u : Fin K → ℝ) (lo hi : ℝ), lo < hi → (∀ i, lo ≤ u i ∧ u i ≤ hi) →
      ∑ i ∈ Finset.univ.filter (fun i : Fin K => (∑ j, p j * u j) + ε ≤ u i), p i ≤
        Real.exp (-2 * ε ^ 2 / (hi - lo) ^ 2) := by
    intro u lo hi hlohi hu
    set t := 4 * ε / (hi - lo) ^ 2
    have hhl_pos : 0 < hi - lo := by linarith
    have ht_pos : 0 < t := by positivity
    have hmarkov : (∑ i ∈ Finset.univ.filter (fun i : Fin K => (∑ j, p j * u j) + ε ≤ u i), p i) *
        Real.exp (t * ε) ≤ Real.exp (t ^ 2 * (hi - lo) ^ 2 / 8) := by
      calc (∑ i ∈ Finset.univ.filter (fun i : Fin K => (∑ j, p j * u j) + ε ≤ u i), p i) *
              Real.exp (t * ε)
          = ∑ i ∈ Finset.univ.filter (fun i : Fin K => (∑ j, p j * u j) + ε ≤ u i),
              p i * Real.exp (t * ε) := Finset.sum_mul _ _ _
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin K => (∑ j, p j * u j) + ε ≤ u i),
              p i * Real.exp (t * (u i - ∑ j, p j * u j)) := by
            refine Finset.sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left ?_ (hp i).le
            have hmem := (Finset.mem_filter.mp hi').2
            exact Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ ∑ i : Fin K, p i * Real.exp (t * (u i - ∑ j, p j * u j)) :=
            Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hp i).le (Real.exp_pos _).le
        _ ≤ Real.exp (t ^ 2 * (hi - lo) ^ 2 / 8) := hmgf u lo hi hu t
    have hdiv := (le_div_iff₀ (Real.exp_pos (t * ε))).mpr hmarkov
    rw [← Real.exp_sub] at hdiv
    have hexp_eq : t ^ 2 * (hi - lo) ^ 2 / 8 - t * ε = -2 * ε ^ 2 / (hi - lo) ^ 2 := by
      dsimp only [t]; field_simp [(by linarith : hi - lo ≠ 0)]; ring
    rwa [hexp_eq] at hdiv
  have hup := hchernoff_1 v a b hab hv
  have hlo : ∑ i ∈ Finset.univ.filter (fun i : Fin K => v i ≤ μ - ε), p i ≤
      Real.exp (-2 * ε ^ 2 / (b - a) ^ 2) := by
    have hneg_mean : ∑ j : Fin K, p j * (-v j) = -μ := by
      dsimp only [μ]; simp_rw [mul_neg, Finset.sum_neg_distrib]
    have h0 := hchernoff_1 (fun i => -v i) (-b) (-a) (by linarith)
      (fun i => ⟨by linarith [(hv i).2], by linarith [(hv i).1]⟩)
    rw [hneg_mean] at h0
    have hfilt : Finset.univ.filter (fun i : Fin K => v i ≤ μ - ε) =
        Finset.univ.filter (fun i : Fin K => -μ + ε ≤ -v i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor <;> intro h <;> linarith
    have hsq_eq : (-a - -b) ^ 2 = (b - a) ^ 2 := by ring
    rw [hsq_eq] at h0
    rw [hfilt]; exact h0
  have h2side : ∑ i ∈ Finset.univ.filter (fun i : Fin K => ε ≤ |v i - μ|), p i ≤
      2 * Real.exp (-2 * ε ^ 2 / (b - a) ^ 2) := by
    let Su := Finset.univ.filter (fun i : Fin K => μ + ε ≤ v i)
    let Sl := Finset.univ.filter (fun i : Fin K => v i ≤ μ - ε)
    have hsub : Finset.univ.filter (fun i : Fin K => ε ≤ |v i - μ|) ⊆ Su ∪ Sl := by
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      rw [le_abs] at h
      refine Finset.mem_union.mpr ?_
      rcases h with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith⟩)
    have hunion : ∑ i ∈ Su ∪ Sl, p i ≤ (∑ i ∈ Su, p i) + ∑ i ∈ Sl, p i := by
      have h := Finset.sum_union_inter (s₁ := Su) (s₂ := Sl) (f := p)
      have hnn : 0 ≤ ∑ i ∈ Su ∩ Sl, p i := Finset.sum_nonneg fun i _ => (hp i).le
      linarith
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin K => ε ≤ |v i - μ|), p i
        ≤ ∑ i ∈ Su ∪ Sl, p i := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (hp i).le
      _ ≤ (∑ i ∈ Su, p i) + ∑ i ∈ Sl, p i := hunion
      _ ≤ 2 * Real.exp (-2 * ε ^ 2 / (b - a) ^ 2) := by linarith
  -- 3. Exact n-sample i.i.d. MGF factorization
  have hiid_mgf : ∀ (u : Fin K → ℝ) (lo hi : ℝ), (∀ i, lo ≤ u i ∧ u i ≤ hi) →
      ∀ t : ℝ, ∑ x : Fin n → Fin K, (∏ j : Fin n, p (x j)) *
          Real.exp (t * ((∑ j : Fin n, u (x j)) / (n : ℝ) - ∑ i, p i * u i)) ≤
        Real.exp (t ^ 2 * (hi - lo) ^ 2 / (8 * (n : ℝ))) := by
    intro u lo hi hu t
    set μu := ∑ i : Fin K, p i * u i
    have hfac : ∑ x : Fin n → Fin K, (∏ j : Fin n, p (x j)) *
          Real.exp (t * ((∑ j : Fin n, u (x j)) / (n : ℝ) - μu)) =
        ∏ _j : Fin n, ∑ i : Fin K, p i * Real.exp ((t / (n : ℝ)) * (u i - μu)) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 1; congr 1
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [Finset.sum_const]
      field_simp [hn_pos.ne']
    rw [hfac]
    have h1d := hmgf u lo hi hu (t / (n : ℝ))
    have h1d_nn : 0 ≤ ∑ i : Fin K, p i * Real.exp ((t / (n : ℝ)) * (u i - μu)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (Real.exp_pos _).le
    calc ∏ _j : Fin n, ∑ i : Fin K, p i * Real.exp ((t / (n : ℝ)) * (u i - μu))
        = (∑ i : Fin K, p i * Real.exp ((t / (n : ℝ)) * (u i - μu))) ^ n := by simp [Finset.prod_const]
      _ ≤ (Real.exp ((t / (n : ℝ)) ^ 2 * (hi - lo) ^ 2 / 8)) ^ n := pow_le_pow_left₀ h1d_nn h1d n
      _ = Real.exp ((n : ℝ) * ((t / (n : ℝ)) ^ 2 * (hi - lo) ^ 2 / 8)) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (t ^ 2 * (hi - lo) ^ 2 / (8 * (n : ℝ))) := by
          congr 1; field_simp [hn_pos.ne']
  -- 4. n-sample two-sided Hoeffding concentration
  have hiid_1 : ∀ (u : Fin K → ℝ) (lo hi : ℝ), lo < hi → (∀ i, lo ≤ u i ∧ u i ≤ hi) →
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K =>
          (∑ i, p i * u i) + ε ≤ (∑ j : Fin n, u (x j)) / (n : ℝ)),
        ∏ j : Fin n, p (x j) ≤ Real.exp (-2 * (n : ℝ) * ε ^ 2 / (hi - lo) ^ 2) := by
    intro u lo hi hlohi hu
    set μu := ∑ i : Fin K, p i * u i
    set t := 4 * (n : ℝ) * ε / (hi - lo) ^ 2
    have hhl_pos : 0 < hi - lo := by linarith
    have ht_pos : 0 < t := by positivity
    have hmarkov : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K =>
            μu + ε ≤ (∑ j : Fin n, u (x j)) / (n : ℝ)), ∏ j : Fin n, p (x j)) *
          Real.exp (t * ε) ≤ Real.exp (t ^ 2 * (hi - lo) ^ 2 / (8 * (n : ℝ))) := by
      calc _ = ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K =>
              μu + ε ≤ (∑ j : Fin n, u (x j)) / (n : ℝ)),
              (∏ j : Fin n, p (x j)) * Real.exp (t * ε) := Finset.sum_mul _ _ _
        _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K =>
              μu + ε ≤ (∑ j : Fin n, u (x j)) / (n : ℝ)),
              (∏ j : Fin n, p (x j)) * Real.exp (t * ((∑ j : Fin n, u (x j)) / (n : ℝ) - μu)) := by
            refine Finset.sum_le_sum fun x hx =>
              mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => (hp (x j)).le)
            have hmem := (Finset.mem_filter.mp hx).2
            exact Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ ∑ x : Fin n → Fin K,
              (∏ j : Fin n, p (x j)) * Real.exp (t * ((∑ j : Fin n, u (x j)) / (n : ℝ) - μu)) :=
            Finset.sum_le_univ_sum_of_nonneg fun x =>
              mul_nonneg (Finset.prod_nonneg fun j _ => (hp (x j)).le) (Real.exp_pos _).le
        _ ≤ Real.exp (t ^ 2 * (hi - lo) ^ 2 / (8 * (n : ℝ))) := hiid_mgf u lo hi hu t
    have hdiv := (le_div_iff₀ (Real.exp_pos (t * ε))).mpr hmarkov
    rw [← Real.exp_sub] at hdiv
    have hexp_eq : t ^ 2 * (hi - lo) ^ 2 / (8 * (n : ℝ)) - t * ε =
        -2 * (n : ℝ) * ε ^ 2 / (hi - lo) ^ 2 := by
      dsimp only [t]; field_simp [hn_pos.ne', (by linarith : hi - lo ≠ 0)]; ring
    rwa [hexp_eq] at hdiv
  have hiid_up := hiid_1 v a b hab hv
  have hiid_lo : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K =>
          (∑ j : Fin n, v (x j)) / (n : ℝ) ≤ μ - ε), ∏ j : Fin n, p (x j) ≤
        Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
    have hneg_mean : ∑ i : Fin K, p i * (-v i) = -μ := by
      dsimp only [μ]; simp_rw [mul_neg, Finset.sum_neg_distrib]
    have h0 := hiid_1 (fun i => -v i) (-b) (-a) (by linarith)
      (fun i => ⟨by linarith [(hv i).2], by linarith [(hv i).1]⟩)
    rw [hneg_mean] at h0
    have hfilt : Finset.univ.filter (fun x : Fin n → Fin K =>
          (∑ j : Fin n, v (x j)) / (n : ℝ) ≤ μ - ε) =
        Finset.univ.filter (fun x : Fin n → Fin K =>
          -μ + ε ≤ (∑ j : Fin n, -v (x j)) / (n : ℝ)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.sum_neg_distrib, neg_div]
      constructor <;> intro h <;> linarith
    have hsq_eq : (-a - -b) ^ 2 = (b - a) ^ 2 := by ring
    rw [hsq_eq] at h0
    rw [hfilt]; exact h0
  have hiid_2 : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K =>
          ε ≤ |(∑ j : Fin n, v (x j)) / (n : ℝ) - μ|), ∏ j : Fin n, p (x j) ≤
        2 * Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
    let Su := Finset.univ.filter (fun x : Fin n → Fin K => μ + ε ≤ (∑ j : Fin n, v (x j)) / (n : ℝ))
    let Sl := Finset.univ.filter (fun x : Fin n → Fin K => (∑ j : Fin n, v (x j)) / (n : ℝ) ≤ μ - ε)
    have hsub : Finset.univ.filter (fun x : Fin n → Fin K =>
        ε ≤ |(∑ j : Fin n, v (x j)) / (n : ℝ) - μ|) ⊆ Su ∪ Sl := by
      intro x hx
      have h := (Finset.mem_filter.mp hx).2
      rw [le_abs] at h
      refine Finset.mem_union.mpr ?_
      rcases h with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by linarith⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by linarith⟩)
    have hunion : ∑ x ∈ Su ∪ Sl, ∏ j : Fin n, p (x j) ≤
        (∑ x ∈ Su, ∏ j : Fin n, p (x j)) + ∑ x ∈ Sl, ∏ j : Fin n, p (x j) := by
      have h := Finset.sum_union_inter (s₁ := Su) (s₂ := Sl) (f := fun x : Fin n → Fin K => ∏ j : Fin n, p (x j))
      have hnn : 0 ≤ ∑ x ∈ Su ∩ Sl, ∏ j : Fin n, p (x j) :=
        Finset.sum_nonneg fun x _ => Finset.prod_nonneg fun j _ => (hp (x j)).le
      linarith
    calc _ ≤ ∑ x ∈ Su ∪ Sl, ∏ j : Fin n, p (x j) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
              Finset.prod_nonneg fun j _ => (hp (x j)).le
      _ ≤ (∑ x ∈ Su, ∏ j : Fin n, p (x j)) + ∑ x ∈ Sl, ∏ j : Fin n, p (x j) := hunion
      _ ≤ 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2) := by linarith
  exact ⟨hup, h2side, hiid_mgf v a b hv, hiid_2⟩

end ChernoffHoeffding

/-! ### 3. Exact `Boltzmann–Gibbs` RLHF Free-Energy Improvement Bound -/

section GibbsFreeEnergy

/-- **D23 Theorem 3 (`Boltzmann–Gibbs` RLHF Free-Energy Improvement via `Hoeffding`)**:
For ANY `K ≥ 1`, strictly positive reference `q ∈ Δ_K`, bounded reward `r ∈ [a, b]`, and `β > 0`:
**`0 ≤ cgfVec q r β / β - ∑ i, q i * r i ∧ cgfVec q r β / β - ∑ i, q i * r i ≤ β * (b - a) ^ 2 / 8`**! -/
theorem boltzmann_gibbs_free_energy_hoeffding {K : ℕ} (hK : 1 ≤ K) (q r : Fin K → ℝ)
    (a b β : ℝ) (hq : ∀ i, 0 < q i) (hsq : ∑ i : Fin K, q i = 1)
    (hr : ∀ i : Fin K, a ≤ r i ∧ r i ≤ b) (hβ : 0 < β) :
    0 ≤ cgfVec q r β / β - ∑ i : Fin K, q i * r i ∧
    cgfVec q r β / β - ∑ i : Fin K, q i * r i ≤ β * (b - a) ^ 2 / 8 := by
  have hh := (discrete_hoeffding_lemma hK q r a b hq hsq hr).2.2 β
  have hup : cgfVec q r β / β - ∑ i : Fin K, q i * r i ≤ β * (b - a) ^ 2 / 8 := by
    have hdiv := div_le_div_of_nonneg_right hh hβ.le
    have h1 : (cgfVec q r β - β * ∑ i : Fin K, q i * r i) / β =
        cgfVec q r β / β - ∑ i : Fin K, q i * r i := by field_simp [hβ.ne']
    have h2 : β ^ 2 * (b - a) ^ 2 / 8 / β = β * (b - a) ^ 2 / 8 := by field_simp [hβ.ne']
    linarith
  have hlo : 0 ≤ cgfVec q r β / β - ∑ i : Fin K, q i * r i := by
    have hne : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    have hZpos : 0 < ∑ i : Fin K, q i * Real.exp (β * r i) :=
      Finset.sum_pos (fun i _ => mul_pos (hq i) (Real.exp_pos _)) Finset.univ_nonempty
    let Z := ∑ i : Fin K, q i * Real.exp (β * r i)
    have hgibbs : ∑ i : Fin K, q i * Real.log (Real.exp (β * r i) / Z) ≤
        ∑ i : Fin K, q i * (Real.exp (β * r i) / Z - 1) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos _) hZpos)) (hq i).le
    have hrhs : ∑ i : Fin K, q i * (Real.exp (β * r i) / Z - 1) = 0 := by
      have : ∀ i : Fin K, q i * (Real.exp (β * r i) / Z - 1) =
          q i * Real.exp (β * r i) / Z - q i := fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, ← Finset.sum_div,
        div_self hZpos.ne', hsq, sub_self]
    have hlhs : ∑ i : Fin K, q i * Real.log (Real.exp (β * r i) / Z) =
        β * (∑ i : Fin K, q i * r i) - cgfVec q r β := by
      unfold cgfVec
      have : ∀ i : Fin K, q i * Real.log (Real.exp (β * r i) / Z) =
          β * (q i * r i) - q i * Real.log Z := fun i => by
        rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]; ring
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, hsq, one_mul]
    have hineq : β * (∑ i : Fin K, q i * r i) ≤ cgfVec q r β := by linarith
    have hdiv := div_le_div_of_nonneg_right hineq hβ.le
    rw [mul_div_cancel_left₀ _ hβ.ne'] at hdiv
    linarith
  exact ⟨hlo, hup⟩

end GibbsFreeEnergy

/-! ### 4. Concrete Quantitative Witnesses (`hoeffding_chernoff_gibbs_d23_witness`) -/

section Witnesses

/-- **D23 Theorem 4 (Concrete Quantitative Witnesses — Rademacher `p = (1/2, 1/2), v = (-1, 1)`)**:
1. Exact `log cosh(1) = log ((e + e⁻¹) / 2) ≤ 1 / 2`;
2. Single-sample two-sided Chernoff tail at `ε = 1/2`: `≤ 2 * exp(-1 / 8)`;
3. `n = 16`-sample two-sided Hoeffding tail at `ε = 1/2`: `≤ 2 * exp(-2)`;
4. RLHF Gibbs free-energy gain at `β = 1`: `0 ≤ cgfVec p v 1 ∧ cgfVec p v 1 ≤ 1 / 2`! -/
theorem hoeffding_chernoff_gibbs_d23_witness :
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let v : Fin 2 → ℝ := ![-1, 1]
    (cgfVec p v 1 = Real.log ((Real.exp 1 + Real.exp (-1)) / 2) ∧ cgfVec p v 1 ≤ 1 / 2) ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin 2 => (1 / 2 : ℝ) ≤ |v i - 0|), p i ≤
      2 * Real.exp (-(1 / 8))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin 16 → Fin 2 =>
        (1 / 2 : ℝ) ≤ |(∑ j : Fin 16, v (x j)) / 16 - 0|), ∏ j : Fin 16, p (x j) ≤
      2 * Real.exp (-2)) ∧
    (0 ≤ cgfVec p v 1 ∧ cgfVec p v 1 ≤ 1 / 2) := by
  intro p v
  have hp : ∀ i : Fin 2, 0 < p i := fun i => by fin_cases i <;> simp [p]
  have hsp : ∑ i : Fin 2, p i = 1 := by simp [p, Fin.sum_univ_two]; norm_num
  have hv : ∀ i : Fin 2, (-1 : ℝ) ≤ v i ∧ v i ≤ 1 := fun i => by fin_cases i <;> norm_num [v]
  have hμ : ∑ i : Fin 2, p i * v i = 0 := by simp [p, v, Fin.sum_univ_two]
  have hcgf_eq : cgfVec p v 1 = Real.log ((Real.exp 1 + Real.exp (-1)) / 2) := by
    unfold cgfVec; simp [p, v, Fin.sum_univ_two]; congr 1; ring
  have hg := boltzmann_gibbs_free_energy_hoeffding (K := 2) (by norm_num) p v (-1) 1 1
    hp hsp hv (by norm_num)
  rw [hμ] at hg; norm_num at hg
  have hc := hoeffding_chernoff_tail_and_iid_mgf (K := 2) (n := 16) (by norm_num) (by norm_num)
    p v (-1) 1 (1 / 2) hp hsp (by norm_num) hv (by norm_num)
  have htail1 := hc.2.1
  have htail16 := hc.2.2.2
  have hμ' : (∑ i : Fin 2, p i * v i) = 0 := hμ
  rw [hμ'] at htail1 htail16
  norm_num at htail1 htail16
  exact ⟨⟨hcgf_eq, hg.2⟩,
    by simp_rw [sub_zero]; exact htail1,
    by simp_rw [sub_zero]; exact htail16,
    hg⟩

end Witnesses

end TheoryLab.NNSubRiemannian
