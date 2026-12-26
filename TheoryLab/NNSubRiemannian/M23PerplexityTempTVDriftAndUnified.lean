import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A19MeanCenterLoRAAndSoftplusRes
import TheoryLab.NNSubRiemannian.A22LSEShiftTropicalAndBlock
import TheoryLab.NNSubRiemannian.D22BoltzmannDriftMannAndMaxGap
import TheoryLab.NNSubRiemannian.M16KVQuantHellingerAndMajority
import TheoryLab.NNSubRiemannian.M17PipelineChinchillaAndRenyi
import TheoryLab.NNSubRiemannian.M19OverlapGiniRenyiAndServing
import TheoryLab.NNSubRiemannian.M22LSEDualityAndEnsemble
import TheoryLab.NNSubRiemannian.O20CoCoerciveFWAndKLProx
import TheoryLab.NNSubRiemannian.O23BoltzmannMirrorClipCenterAndLSEStab

/-!
# M23 (`M17 × M19 × M20 × M21 × M22 × D22 × O23 × A22` | Deepens `M-1`, `M-4`, `M-5` — closes Round 14):
# Macroscopic `Perplexity–Temperature` Scaling Law, Sharp `K`-ary `Pinsker/TV` `Boltzmann` Perturbation Bound & Unified `Shift-Invariant Train–Serve–Eval` Theorem

Closes Round 14 (`A22 → O23 → D22 → M23`) by uniting `D22`, `O23`, `A22`, `M22`, `M19`, `M17`, and `M16`:

1. **Temperature-Scaled `Perplexity` & `Rényi₂` Concentration Ceiling (`boltzmann_perplexity_renyi_gap_ceiling`)**:
   - Reuses `D22.boltzmann_entropy_and_max_gap`, `M17.shannonEnt`, `M17.renyi2`, `M17.collProb`,
     `M19.gini_renyi_shannon_perplexity_law`, and `M22.smaxVec`.
   - For ANY `K ≥ 1`, `β > 0`, logits `z : Fin K → ℝ`, attained maximum `zMax`, and `p* = smaxVec (β • z)`:
     - `1 ≤ exp (shannonEnt p*) ≤ K`, `brierLoss p* p* ≤ renyi2 p* ≤ shannonEnt p* ≤ log K`,
       `1 / collProb p* ≤ exp (shannonEnt p*) ≤ K`;
     - **`1 ≤ exp (β * (zMax - ∑ i, p*_i z_i)) ≤ K`**.

2. **Sharp `K`-ary `Pinsker` Inequality & `Boltzmann` Update `Total-Variation` Drift (`sharp_pinsker_tv_le_sqrt_kl_half`, `boltzmann_klprox_tv_drift`)**:
   - Proves the sharp binary Pinsker inequality `2 * (a - b)^2 ≤ a log(a/b) + (1-a) log((1-a)/(1-b))`
     and lifts it via the binary partition `S = {i | p_i ≥ q_i}` + log-sum inequality to arbitrary `K ≥ 1`:
     **`2 * (tvDist p q)^2 ≤ klDiv p q`**, **`tvDist p q ≤ √(klDiv p q / 2)`**, and **`∑ |p_i - q_i| ≤ √(2 * klDiv p q)`**.
   - Composes with `D22.perturbed_klprox_kl_drift` (unnormalized positive prior `q` allowed!) to prove:
     **`tvDist (p*(g)) (p*(g')) ≤ √(η * δ)`** and **`∑ |p*(g)_i - p*(g')_i| ≤ 2 * √(η * δ)`**!

3. **End-to-End `Shift-Invariant` Block + `Mann` Mean-Damping + `3D` Train–Serve Law (`unified_shift_mann_train_serve_law`)**:
   - Composes `A22.layernorm_unitproj_softplus_block`, `D22.mann_clip_center_iteration`, and
     `M22.unified_train_infer_scaling_law` into one unified Round-14 certificate spanning architecture
     (`(1 + |α_res|)^L`), dynamics (mean damping `(1 - lam)^t`), training (`η_3D ≥ 1 / p`), and serving
     (`S_base < S_gqa_int4 < S_total` with exact GPU memory saturation).

4. **Concrete Quantitative Witnesses (`perplexity_tv_unified_m23_witness`)**:
   - `K = 4, z = (1, 2, 3, 5), β = 10`: `1 ≤ exp (shannonEnt p*) ≤ 4`, `1 ≤ exp (10 * (5 - ∑ p*_i z_i)) ≤ 4`;
   - `K = 2, η = 1/2, δ = 2 → tvDist ≤ 1` AND non-trivial strict witness `K = 2, g = (0, 0), g' = (0, 2), η = 1/8, δ = 2 → tvDist ≤ 1/2 ∧ p ≠ p'`;
   - Unified Round-14 certificate (`9/4`, `4 → 2 → 1`, `η_3D = 4/5 ≥ 1/4`, `10 < 10240/33 < 40861/33`).
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Temperature-Scaled `Perplexity` & `Rényi₂` Concentration Ceiling -/

section PerplexityTemp

/-- **M23 Theorem 1 (Temperature-Scaled `Perplexity`, `Rényi₂` Hierarchy & `Exp-Gap` Ceiling)**:
Reusing `D22.boltzmann_entropy_and_max_gap`, `M17.shannonEnt`, `M17.renyi2`, `M17.collProb`,
`M19.gini_renyi_shannon_perplexity_law`, and `M22.smaxVec`. -/
theorem boltzmann_perplexity_renyi_gap_ceiling {K : ℕ} (hK : 1 ≤ K) (z : Fin K → ℝ) (zMax : ℝ)
    {β : ℝ} (hβ : 0 < β) (hle : ∀ i : Fin K, z i ≤ zMax) (heq : ∃ i₀ : Fin K, z i₀ = zMax) :
    let pStar := smaxVec (fun i => β * z i)
    (brierLoss pStar pStar ≤ renyi2 pStar ∧
      renyi2 pStar ≤ shannonEnt pStar ∧
      shannonEnt pStar ≤ Real.log (K : ℝ)) ∧
    (1 / collProb pStar ≤ Real.exp (shannonEnt pStar) ∧
      (1 : ℝ) ≤ Real.exp (shannonEnt pStar) ∧
      Real.exp (shannonEnt pStar) ≤ (K : ℝ)) ∧
    ((1 : ℝ) ≤ Real.exp (β * (zMax - ∑ i : Fin K, pStar i * z i)) ∧
      Real.exp (β * (zMax - ∑ i : Fin K, pStar i * z i)) ≤ (K : ℝ)) := by
  intro pStar
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdual := lse_entropy_legendre_duality hK (fun i => β * z i)
  have hp_pos : ∀ i : Fin K, 0 < pStar i := hdual.1.1
  have hsp : ∑ i : Fin K, pStar i = 1 := hdual.1.2
  have hm19 := (gini_renyi_shannon_perplexity_law hK).1 pStar hp_pos hsp
  have hd22 := boltzmann_entropy_and_max_gap hK z zMax hβ hle heq
  have hent_eq : finEnt pStar = shannonEnt pStar := rfl
  have hent_nn : 0 ≤ shannonEnt pStar := by rw [← hent_eq]; exact hd22.1.1
  have hgap_nn : 0 ≤ β * (zMax - ∑ i : Fin K, pStar i * z i) :=
    mul_nonneg hβ.le hd22.2.1
  have hgap_le : β * (zMax - ∑ i : Fin K, pStar i * z i) ≤ Real.log (K : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hd22.2.2 hβ.le
    have hsimp : β * (Real.log (K : ℝ) / β) = Real.log (K : ℝ) := by field_simp [hβ.ne']
    linarith
  have hexp_gap_le : Real.exp (β * (zMax - ∑ i : Fin K, pStar i * z i)) ≤ (K : ℝ) := by
    calc Real.exp (β * (zMax - ∑ i : Fin K, pStar i * z i))
        ≤ Real.exp (Real.log (K : ℝ)) := Real.exp_le_exp.mpr hgap_le
      _ = (K : ℝ) := Real.exp_log hKpos
  exact ⟨hm19.1,
    ⟨hm19.2.2.1, Real.one_le_exp hent_nn, hm19.2.2.2⟩,
    ⟨Real.one_le_exp hgap_nn, hexp_gap_le⟩⟩

end PerplexityTemp

/-! ### 2. Sharp `K`-ary `Pinsker` Inequality & `Boltzmann` Update `TV` Drift -/

section SharpPinskerTV

/-- Private sharp Bernoulli Pinsker inequality `2 * (a - b)^2 ≤ a log(a/b) + (1-a) log((1-a)/(1-b))`
for `a, b ∈ (0, 1)`. (Inlined cleanly to avoid `shannonEnt` namespace clash between `M14` and `M17`.) -/
private theorem bernoulli_pinsker_sharp {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  let g : ℝ → ℝ := fun t =>
    t * Real.log (t / b) + (1 - t) * Real.log ((1 - t) / (1 - b)) - 2 * (t - b) ^ 2
  let g' : ℝ → ℝ := fun t =>
    Real.log (t / b) - Real.log ((1 - t) / (1 - b)) - 4 * (t - b)
  let g'' : ℝ → ℝ := fun t => (1 - 2 * t) ^ 2 / (t * (1 - t))
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun x : ℝ => x * Real.log (x / b)) (Real.log (t / b) + 1) t := by
      have hl : HasDerivAt (fun x : ℝ => Real.log (x / b)) (t⁻¹) t := by
        have h := (Real.hasDerivAt_log (div_pos ht0 hb0).ne').comp t
          ((hasDerivAt_id t).div_const b)
        convert h using 1; field_simp [ht0.ne', hb0.ne']
      convert (hasDerivAt_id t).mul hl using 1
      dsimp only [id_eq]; field_simp [ht0.ne']
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log ((1 - x) / (1 - b)))
        (-Real.log ((1 - t) / (1 - b)) - 1) t := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hl : HasDerivAt (fun x : ℝ => Real.log ((1 - x) / (1 - b))) (-(1 - t)⁻¹) t := by
        have h := (Real.hasDerivAt_log (div_pos ht1 (by linarith : 0 < 1 - b)).ne').comp t
          (hsub.div_const (1 - b))
        convert h using 1; field_simp [ht1.ne', (by linarith : 1 - b ≠ 0)]
      convert hsub.mul hl using 1
      field_simp [ht1.ne']; ring
    have h3 : HasDerivAt (fun x : ℝ => 2 * (x - b) ^ 2) (4 * (t - b)) t := by
      have hp : HasDerivAt (fun x : ℝ => (x - b) ^ 2) (2 * (t - b)) t := by
        simpa using ((hasDerivAt_id t).sub_const b).pow 2
      convert hp.const_mul 2 using 1; ring
    convert (h1.add h2).sub h3 using 1
    dsimp only [g']; ring
  have hg'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g' (g'' t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun x : ℝ => Real.log (x / b)) (t⁻¹) t := by
      have h := (Real.hasDerivAt_log (div_pos ht0 hb0).ne').comp t
        ((hasDerivAt_id t).div_const b)
      convert h using 1; field_simp [ht0.ne', hb0.ne']
    have h2 : HasDerivAt (fun x : ℝ => Real.log ((1 - x) / (1 - b))) (-(1 - t)⁻¹) t := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have h := (Real.hasDerivAt_log (div_pos ht1 (by linarith : 0 < 1 - b)).ne').comp t
        (hsub.div_const (1 - b))
      convert h using 1; field_simp [ht1.ne', (by linarith : 1 - b ≠ 0)]
    have h3 : HasDerivAt (fun x : ℝ => 4 * (x - b)) 4 t := by
      simpa using ((hasDerivAt_id t).sub_const b).const_mul 4
    convert (h1.sub h2).sub h3 using 1
    dsimp only [g'']; field_simp [ht0.ne', ht1.ne']; ring
  have hg'_mono : MonotoneOn g' (Set.Ioo (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · exact fun t ht => (hg'_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htI : t ∈ Set.Ioo (0 : ℝ) 1 := interior_subset ht
      rw [(hg'_deriv t htI).deriv]
      dsimp only [g'']
      exact div_nonneg (sq_nonneg _) (mul_pos htI.1 (by linarith [htI.2])).le
  have hgb : g b = 0 := by
    dsimp only [g]
    rw [div_self hb0.ne', div_self (by linarith : 1 - b ≠ 0), Real.log_one]
    ring
  have hg'b : g' b = 0 := by
    dsimp only [g']
    rw [div_self hb0.ne', div_self (by linarith : 1 - b ≠ 0), Real.log_one]
    ring
  have hg_ge : 0 ≤ g a := by
    rcases le_total b a with hba | hab
    · have hmono : MonotoneOn g (Set.Icc b a) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc b a) ?_ ?_ ?_
        · exact fun t ht =>
            (hg_deriv t ⟨lt_of_lt_of_le hb0 ht.1, lt_of_le_of_lt ht.2 ha1⟩).continuousAt.continuousWithinAt
        · intro t ht
          have hmem : t ∈ Set.Ioo b a := by rwa [interior_Icc] at ht
          exact (hg_deriv t ⟨lt_trans hb0 hmem.1, lt_trans hmem.2 ha1⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          have hmem : t ∈ Set.Ioo b a := by rwa [interior_Icc] at ht
          have htI : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hb0 hmem.1, lt_trans hmem.2 ha1⟩
          rw [(hg_deriv t htI).deriv]
          have := hg'_mono ⟨hb0, hb1⟩ htI hmem.1.le
          linarith
      rw [← hgb]
      exact hmono ⟨le_rfl, hba⟩ ⟨hba, le_rfl⟩ hba
    · have hanti : AntitoneOn g (Set.Icc a b) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
        · exact fun t ht =>
            (hg_deriv t ⟨lt_of_lt_of_le ha0 ht.1, lt_of_le_of_lt ht.2 hb1⟩).continuousAt.continuousWithinAt
        · intro t ht
          have hmem : t ∈ Set.Ioo a b := by rwa [interior_Icc] at ht
          exact (hg_deriv t ⟨lt_trans ha0 hmem.1, lt_trans hmem.2 hb1⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          have hmem : t ∈ Set.Ioo a b := by rwa [interior_Icc] at ht
          have htI : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans ha0 hmem.1, lt_trans hmem.2 hb1⟩
          rw [(hg_deriv t htI).deriv]
          have := hg'_mono htI ⟨hb0, hb1⟩ hmem.2.le
          linarith
      rw [← hgb]
      exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only [g] at hg_ge; linarith

/-- Private log-sum inequality on a nonempty subset `S : Finset (Fin K)`. -/
private theorem log_sum_ineq_subset {K : ℕ} (S : Finset (Fin K)) (hS : S.Nonempty)
    (p q : Fin K → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    (∑ i ∈ S, p i) * Real.log ((∑ i ∈ S, p i) / (∑ i ∈ S, q i)) ≤
      ∑ i ∈ S, p i * Real.log (p i / q i) := by
  let P := ∑ i ∈ S, p i
  let Q := ∑ i ∈ S, q i
  have hP : 0 < P := Finset.sum_pos (fun i _ => hp i) hS
  have hQ : 0 < Q := Finset.sum_pos (fun i _ => hq i) hS
  have hgibbs : ∑ i ∈ S, p i * Real.log ((q i * P) / (p i * Q)) ≤
      ∑ i ∈ S, p i * ((q i * P) / (p i * Q) - 1) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hpos : 0 < (q i * P) / (p i * Q) :=
      div_pos (mul_pos (hq i) hP) (mul_pos (hp i) hQ)
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) (hp i).le
  have hrhs : ∑ i ∈ S, p i * ((q i * P) / (p i * Q) - 1) = 0 := by
    have hterm : ∀ i ∈ S, p i * ((q i * P) / (p i * Q) - 1) = (P / Q) * q i - p i := by
      intro i _; field_simp [(hp i).ne', hQ.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (P / Q) * Q - P = 0
    field_simp [hQ.ne']; ring
  have hlhs : ∑ i ∈ S, p i * Real.log ((q i * P) / (p i * Q)) =
      P * Real.log (P / Q) - ∑ i ∈ S, p i * Real.log (p i / q i) := by
    have hterm : ∀ i ∈ S, p i * Real.log ((q i * P) / (p i * Q)) =
        p i * Real.log (P / Q) - p i * Real.log (p i / q i) := by
      intro i _
      have heq : (q i * P) / (p i * Q) = (P / Q) / (p i / q i) := by
        field_simp [(hp i).ne', (hq i).ne', hQ.ne']
      rw [heq, Real.log_div (div_pos hP hQ).ne' (div_pos (hp i) (hq i)).ne']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  linarith

/-- **M23 Lemma 2a (Sharp General `K`-ary `Pinsker` Inequality)**:
For ANY `K ≥ 1` and strictly positive `p, q : Fin K → ℝ` (`∑ p_i = 1`, `∑ q_i = 1`):
1. `2 * (tvDist p q) ^ 2 ≤ klDiv p q`;
2. `tvDist p q ≤ Real.sqrt (klDiv p q / 2)`;
3. `∑ i : Fin K, |p i - q i| ≤ Real.sqrt (2 * klDiv p q)`. -/
theorem sharp_pinsker_tv_le_sqrt_kl_half {K : ℕ} (p q : Fin K → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i : Fin K, p i = 1) (hsq : ∑ i : Fin K, q i = 1) :
    2 * (tvDist p q) ^ 2 ≤ klDiv p q ∧
    tvDist p q ≤ Real.sqrt (klDiv p q / 2) ∧
    ∑ i : Fin K, |p i - q i| ≤ Real.sqrt (2 * klDiv p q) := by
  let S : Finset (Fin K) := Finset.univ.filter fun i => q i ≤ p i
  let P := ∑ i ∈ S, p i
  let Q := ∑ i ∈ S, q i
  have hPc : ∑ i ∈ Sᶜ, p i = 1 - P := by
    have := Finset.sum_add_sum_compl S p; linarith
  have hQc : ∑ i ∈ Sᶜ, q i = 1 - Q := by
    have := Finset.sum_add_sum_compl S q; linarith
  have htv_eq : tvDist p q = P - Q := by
    have hsplit : ∑ i : Fin K, |p i - q i| =
        (∑ i ∈ S, |p i - q i|) + ∑ i ∈ Sᶜ, |p i - q i| :=
      (Finset.sum_add_sum_compl S (fun i => |p i - q i|)).symm
    have h1 : ∑ i ∈ S, |p i - q i| = P - Q := by
      have : ∀ i ∈ S, |p i - q i| = p i - q i := fun i hi =>
        abs_of_nonneg (by linarith [(Finset.mem_filter.mp hi).2])
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
    have h2 : ∑ i ∈ Sᶜ, |p i - q i| = (1 - Q) - (1 - P) := by
      have : ∀ i ∈ Sᶜ, |p i - q i| = q i - p i := fun i hi => by
        have hn : ¬ (q i ≤ p i) := fun h => (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        rw [abs_of_neg (by linarith)]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, hQc, hPc]
    unfold tvDist; rw [hsplit, h1, h2]; ring
  have hkl_nn : 0 ≤ klDiv p q := by
    have hle : ∑ i : Fin K, p i * Real.log (q i / p i) ≤
        ∑ i : Fin K, p i * (q i / p i - 1) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))) (hp i).le
    have hrhs : ∑ i : Fin K, p i * (q i / p i - 1) = 0 := by
      have : ∀ i : Fin K, p i * (q i / p i - 1) = q i - p i := fun i => by
        rw [mul_sub, mul_div_cancel₀ _ (hp i).ne', mul_one]
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, hsq, hsp, sub_self]
    have hneg : ∑ i : Fin K, p i * Real.log (q i / p i) = -klDiv p q := by
      unfold klDiv; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_neg, ← Real.log_inv, inv_div]
    linarith
  have hsq_bound : 2 * (tvDist p q) ^ 2 ≤ klDiv p q := by
    by_cases hSempty : S = ∅
    · have hP0 : P = 0 := by simp [P, hSempty]
      have hQ0 : Q = 0 := by simp [Q, hSempty]
      rw [htv_eq, hP0, hQ0]; simpa using hkl_nn
    · by_cases hScempty : Sᶜ = ∅
      · have hSuniv : S = Finset.univ := Finset.eq_univ_of_forall fun i => by
          by_contra hi
          have hmem : i ∈ Sᶜ := Finset.mem_compl.mpr hi
          rw [hScempty] at hmem
          exact absurd hmem (Finset.notMem_empty i)
        have hP1 : P = 1 := by simp [P, hSuniv, hsp]
        have hQ1 : Q = 1 := by simp [Q, hSuniv, hsq]
        rw [htv_eq, hP1, hQ1]; simpa using hkl_nn
      · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
        have hScne : Sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hScempty
        have hP0 : 0 < P := Finset.sum_pos (fun i _ => hp i) hSne
        have hQ0 : 0 < Q := Finset.sum_pos (fun i _ => hq i) hSne
        have hPc0 : 0 < 1 - P := by rw [← hPc]; exact Finset.sum_pos (fun i _ => hp i) hScne
        have hQc0 : 0 < 1 - Q := by rw [← hQc]; exact Finset.sum_pos (fun i _ => hq i) hScne
        have hP1 : P < 1 := by linarith
        have hQ1 : Q < 1 := by linarith
        have hls1 := log_sum_ineq_subset S hSne p q hp hq
        have hls2 := log_sum_ineq_subset Sᶜ hScne p q hp hq
        rw [hPc, hQc] at hls2
        have hsplit_kl : klDiv p q =
            (∑ i ∈ S, p i * Real.log (p i / q i)) + ∑ i ∈ Sᶜ, p i * Real.log (p i / q i) :=
          (Finset.sum_add_sum_compl S (fun i => p i * Real.log (p i / q i))).symm
        have hbp := bernoulli_pinsker_sharp hP0 hP1 hQ0 hQ1
        rw [htv_eq]; linarith
  have htv_nn : 0 ≤ tvDist p q := by
    unfold tvDist; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have htv_sqrt : tvDist p q ≤ Real.sqrt (klDiv p q / 2) := by
    calc tvDist p q = Real.sqrt ((tvDist p q) ^ 2) := (Real.sqrt_sq htv_nn).symm
      _ ≤ Real.sqrt (klDiv p q / 2) := Real.sqrt_le_sqrt (by linarith)
  have hl1_sqrt : ∑ i : Fin K, |p i - q i| ≤ Real.sqrt (2 * klDiv p q) := by
    have hsum_eq : ∑ i : Fin K, |p i - q i| = 2 * tvDist p q := by unfold tvDist; ring
    rw [hsum_eq]
    calc 2 * tvDist p q = Real.sqrt ((2 * tvDist p q) ^ 2) :=
          (Real.sqrt_sq (mul_nonneg (by norm_num) htv_nn)).symm
      _ ≤ Real.sqrt (2 * klDiv p q) := Real.sqrt_le_sqrt (by nlinarith)
  exact ⟨hsq_bound, htv_sqrt, hl1_sqrt⟩

/-- **M23 Theorem 2 (Sharp `Boltzmann` / `KL`-Proximal `Total-Variation` Drift Stability)**:
Composes `D22.perturbed_klprox_kl_drift` with `sharp_pinsker_tv_le_sqrt_kl_half`:
For ANY `K ≥ 1`, strictly positive prior `q` (normalization not even needed!), step size `η > 0`,
and gradient vectors `g, g'` with `∀ i, |g i - g' i| ≤ δ`:
- `0 ≤ tvDist p p'`;
- `2 * (tvDist p p') ^ 2 ≤ klDiv p p'`;
- **`tvDist p p' ≤ Real.sqrt (η * δ)`**;
- **`∑ i : Fin K, |p i - p' i| ≤ 2 * Real.sqrt (η * δ)`**! -/
theorem boltzmann_klprox_tv_drift {K : ℕ} (hK : 1 ≤ K) (q g g' : Fin K → ℝ) (η δ : ℝ)
    (hq : ∀ i, 0 < q i) (hη : 0 < η) (hdiff : ∀ i, |g i - g' i| ≤ δ) :
    let p := klProxDist q g η
    let p' := klProxDist q g' η
    0 ≤ tvDist p p' ∧
    2 * (tvDist p p') ^ 2 ≤ klDiv p p' ∧
    tvDist p p' ≤ Real.sqrt (η * δ) ∧
    ∑ i : Fin K, |p i - p' i| ≤ 2 * Real.sqrt (η * δ) := by
  intro p p'
  have hd22 := perturbed_klprox_kl_drift hK q g g' η δ hq hη hdiff
  have hstab := klprox_logz_linf_stability hK q g g' η δ hq hη hdiff
  have hZg : 0 < klProxZ q g η := hstab.1
  have hZg' : 0 < klProxZ q g' η := hstab.2.1
  have hp_pos : ∀ i : Fin K, 0 < p i := fun i =>
    div_pos (mul_pos (hq i) (Real.exp_pos _)) hZg
  have hp'_pos : ∀ i : Fin K, 0 < p' i := fun i =>
    div_pos (mul_pos (hq i) (Real.exp_pos _)) hZg'
  have hsp : ∑ i : Fin K, p i = 1 := by
    dsimp only [p]; unfold klProxDist; rw [← Finset.sum_div]; exact div_self hZg.ne'
  have hsp' : ∑ i : Fin K, p' i = 1 := by
    dsimp only [p']; unfold klProxDist; rw [← Finset.sum_div]; exact div_self hZg'.ne'
  have hpin := sharp_pinsker_tv_le_sqrt_kl_half p p' hp_pos hp'_pos hsp hsp'
  have htv_nn : 0 ≤ tvDist p p' := by
    unfold tvDist; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have htv_le : tvDist p p' ≤ Real.sqrt (η * δ) :=
    le_trans hpin.2.1 (Real.sqrt_le_sqrt (by linarith [hd22.2]))
  have hl1_le : ∑ i : Fin K, |p i - p' i| ≤ 2 * Real.sqrt (η * δ) := by
    have : ∑ i : Fin K, |p i - p' i| = 2 * tvDist p p' := by unfold tvDist; ring
    linarith
  exact ⟨htv_nn, hpin.1, htv_le, hl1_le⟩

end SharpPinskerTV

/-! ### 3. Unified `Shift-Invariant` Block + `Mann` Mean-Damping + `3D` Train–Serve Law -/

section UnifiedRound14

/-- **M23 Theorem 3 (Unified `Shift-Invariant` Architecture + `Mann` Mean-Damping + `3D` Train–Serve Certification)**:
Composes `A22.layernorm_unitproj_softplus_block`, `D22.mann_clip_center_iteration`, and
`M22.unified_train_infer_scaling_law` into one end-to-end Round-14 certificate. -/
theorem unified_shift_mann_train_serve_law
    {d L : ℕ} {α_res C lam : ℝ}
    {c_layer b_tok d_model F B_tp M B_dp B_tok : ℝ} {TP p m N_dp : ℕ}
    {M_gpu M_wt M_kv_base H_q H_kv b₀ b_q b_s α_pre : ℝ} {G : ℕ}
    (hd : 1 ≤ d) (hC : 0 < C) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hc : 0 < c_layer) (hb : 0 < b_tok) (hdm : 0 < d_model) (hF : 0 < F) (hBtp : 0 < B_tp)
    (hTP : 2 ≤ TP) (hM : 0 < M) (hBdp : 0 < B_dp) (hBt : 0 < B_tok)
    (hNdp : 2 ≤ N_dp) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hB_ge : F / (3 * B_dp) ≤ B_tok) (hd_ge : 8 * F / (c_layer * B_tp) ≤ d_model)
    (hmem : M_wt < M_gpu) (hkvb : 0 < M_kv_base)
    (hq : 0 < H_q) (hkv : 0 < H_kv) (hb₀ : 0 < b₀)
    (heff : 0 < kvEffBits b_q b_s G) (hα0 : 0 < α_pre) (hα1 : α_pre < 1)
    (hR1 : 1 < (H_q / H_kv) * kvCompRatio b₀ b_q b_s G)
    (hSb1 : 1 < maxConcSeq M_gpu M_wt M_kv_base 1) :
    let block : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x => resChain (fun _ => α_res) (fun _ => vecSoftplus) L (unitProj (centerVec x))
    let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x => (1 - lam) • x + lam • gradClip C (centerVec x)
    let η_TP := tpCompTime c_layer b_tok d_model F /
      max (tpCompTime c_layer b_tok d_model F) (tpCommTime b_tok d_model TP B_tp)
    let η_DP := dpCompTime M B_tok F / max (dpCompTime M B_tok F) (ringTime M N_dp B_dp)
    let R := (H_q / H_kv) * kvCompRatio b₀ b_q b_s G
    let S_base := maxConcSeq M_gpu M_wt M_kv_base 1
    let S_gqa_int4 := maxConcSeq M_gpu M_wt M_kv_base R
    let S_total := (S_gqa_int4 - α_pre) / (1 - α_pre)
    ((∀ x (c : ℝ), block (x + c • onesVec d) = block x) ∧
      (∀ x y, 1 ≤ ‖centerVec x‖ → 1 ≤ ‖centerVec y‖ →
        ‖block x - block y‖ ≤ (1 + |α_res|) ^ L * ‖x - y‖ ∧
        ‖block x - block y‖ ≤ Real.exp ((L : ℝ) * |α_res|) * ‖x - y‖)) ∧
    ((∀ x y, ‖T x - T y‖ ≤ ‖x - y‖) ∧
      (∀ x xStar, ‖xStar‖ ≤ C → vecMean xStar = 0 → ‖T x - xStar‖ ≤ ‖x - xStar‖) ∧
      (∀ (t : ℕ) x, vecMean (T^[t] x) = (1 - lam) ^ t * vecMean x)) ∧
    ((η_DP * pipeEff p m * η_TP = pipeEff p m ∧ (1 : ℝ) / (p : ℝ) ≤ η_DP * pipeEff p m * η_TP) ∧
      (S_base < S_gqa_int4 ∧ S_gqa_int4 < S_total) ∧
      M_wt + (M_kv_base / R) * (α_pre + S_total * (1 - α_pre)) = M_gpu) := by
  intro block T η_TP η_DP R S_base S_gqa_int4 S_total
  have ha22 := layernorm_unitproj_softplus_block hd α_res L
  have hd22 := mann_clip_center_iteration hd hC hlam0 hlam1
  have hm22 := unified_train_infer_scaling_law hc hb hdm hF hBtp hTP hM hBdp hBt hNdp hp hm
    hB_ge hd_ge hmem hkvb hq hkv hb₀ heff hα0 hα1 hR1 hSb1
  exact ⟨ha22, ⟨hd22.1, hd22.2.2.1, hd22.2.2.2.2⟩, hm22⟩

end UnifiedRound14

/-! ### 4. Concrete Quantitative Witnesses (`perplexity_tv_unified_m23_witness`) -/

section Witnesses

/-- **M23 Theorem 4 (Concrete Quantitative Witnesses — Round 14 Closure)**:
1. `K = 4, z = (1, 2, 3, 5), β = 10`: `1 ≤ exp (shannonEnt p*) ≤ 4`,
   `1 ≤ exp (10 * (5 - ∑ p*_i z_i)) ≤ 4`, `1 / collProb p* ≤ exp (shannonEnt p*) ≤ 4`;
2. `K = 2, q = (1/2, 1/2)`:
   - `(g, g') = ((0, 0), (2, 2)), η = 1/2, δ = 2 → tvDist ≤ 1 ∧ ∑ |p_i - p'_i| ≤ 2`;
   - Non-trivial strict witness `(g, g') = ((0, 0), (0, 2)), η = 1/8, δ = 2 → tvDist ≤ 1/2 ∧ p ≠ p'`;
3. Unified Round-14 train–serve–eval certificate (`9/4`, `4 → 2 → 1`, `η_3D = 4/5 ≥ 1/4`,
   `10 < 10240/33 < 40861/33`). -/
theorem perplexity_tv_unified_m23_witness :
    (let z : Fin 4 → ℝ := ![1, 2, 3, 5]
     let pStar := smaxVec (fun i => (10 : ℝ) * z i)
     ((1 : ℝ) ≤ Real.exp (shannonEnt pStar) ∧ Real.exp (shannonEnt pStar) ≤ 4) ∧
     (1 / collProb pStar ≤ Real.exp (shannonEnt pStar)) ∧
     ((1 : ℝ) ≤ Real.exp (10 * (5 - ∑ i : Fin 4, pStar i * z i)) ∧
       Real.exp (10 * (5 - ∑ i : Fin 4, pStar i * z i)) ≤ 4)) ∧
    (let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     (tvDist (klProxDist q ![0, 0] (1 / 2)) (klProxDist q ![2, 2] (1 / 2)) ≤ 1 ∧
       ∑ i : Fin 2, |klProxDist q ![0, 0] (1 / 2) i - klProxDist q ![2, 2] (1 / 2) i| ≤ 2) ∧
     (tvDist (klProxDist q ![0, 0] (1 / 8)) (klProxDist q ![0, 2] (1 / 8)) ≤ 1 / 2 ∧
       klProxDist q ![0, 0] (1 / 8) ≠ klProxDist q ![0, 2] (1 / 8))) ∧
    (let e := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 3) := e ![1, 4, 7]
     let xStar : EuclideanSpace ℝ (Fin 3) := e ![-3, 0, 3]
     let T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
       fun u => (1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • gradClip 5 (centerVec u)
     (∀ u v : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖centerVec u‖ → 1 ≤ ‖centerVec v‖ →
       ‖resChain (fun _ => (1 / 2 : ℝ)) (fun _ => vecSoftplus) 2 (unitProj (centerVec u)) -
         resChain (fun _ => (1 / 2 : ℝ)) (fun _ => vecSoftplus) 2 (unitProj (centerVec v))‖ ≤
         (9 / 4 : ℝ) * ‖u - v‖) ∧
     (vecMean (T^[2] x) = 1 ∧ ‖T x - xStar‖ ≤ ‖x - xStar‖) ∧
     (pipeEff 4 12 = 4 / 5 ∧ (1 : ℝ) / 4 ≤ pipeEff 4 12 ∧
       maxConcSeq 80 70 1 1 < maxConcSeq 80 70 1 ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128) ∧
       maxConcSeq 80 70 1 ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128) <
         (maxConcSeq 80 70 1 ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128) - 3 / 4) / (1 - 3 / 4))) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    let z : Fin 4 → ℝ := ![1, 2, 3, 5]
    have hle : ∀ i : Fin 4, z i ≤ 5 := fun i => by fin_cases i <;> simp [z] <;> norm_num
    have heq : ∃ i₀ : Fin 4, z i₀ = 5 := ⟨3, by simp [z]⟩
    have hm := boltzmann_perplexity_renyi_gap_ceiling (K := 4) (by norm_num) z 5
      (β := 10) (by norm_num) hle heq
    have hm_cast : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [hm_cast] at hm
    exact ⟨hm.2.1.2, hm.2.1.1, hm.2.2⟩
  · dsimp only
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    have hq : ∀ i : Fin 2, 0 < q i := fun i => by fin_cases i <;> simp [q]
    have h1 := boltzmann_klprox_tv_drift (K := 2) (by norm_num) q ![0, 0] ![2, 2] (1 / 2) 2
      hq (by norm_num) (fun i => by fin_cases i <;> norm_num)
    have h2 := boltzmann_klprox_tv_drift (K := 2) (by norm_num) q ![0, 0] ![0, 2] (1 / 8) 2
      hq (by norm_num) (fun i => by fin_cases i <;> norm_num)
    have hsqrt1 : Real.sqrt ((1 / 2 : ℝ) * 2) = 1 := by norm_num
    have hsqrt2 : Real.sqrt ((1 / 8 : ℝ) * 2) = 1 / 2 := by
      have : (1 / 8 : ℝ) * 2 = (1 / 2) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hsqrt1] at h1
    rw [hsqrt2] at h2
    have hne : klProxDist q ![0, 0] (1 / 8) ≠ klProxDist q ![0, 2] (1 / 8) := by
      intro heq
      have h0 := congr_fun heq 0
      unfold klProxDist klProxZ at h0
      simp [q, Fin.sum_univ_two] at h0
      norm_num at h0
      have hZ1 : (0 : ℝ) < (1 / 2 : ℝ) + 1 / 2 * Real.exp (-(1 / 4)) := by positivity
      have hexp_lt : Real.exp (-(1 / 4 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hmul := congrArg (fun t => t * ((1 / 2 : ℝ) + 1 / 2 * Real.exp (-(1 / 4)))) h0
      dsimp only at hmul
      rw [div_mul_cancel₀ _ hZ1.ne'] at hmul
      linarith
    exact ⟨⟨by linarith [h1.2.2.1], by linarith [h1.2.2.2]⟩,
      ⟨by linarith [h2.2.2.1], hne⟩⟩
  · dsimp only
    let e := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    let x : EuclideanSpace ℝ (Fin 3) := e ![1, 4, 7]
    let xStar : EuclideanSpace ℝ (Fin 3) := e ![-3, 0, 3]
    have hu := unified_shift_mann_train_serve_law
      (d := 3) (L := 2) (α_res := 1 / 2) (C := 5) (lam := 1 / 2)
      (c_layer := 24) (b_tok := 16) (d_model := 512) (F := 960) (B_tp := 1)
      (M := 7) (B_dp := 1) (B_tok := 400) (TP := 8) (p := 4) (m := 12) (N_dp := 64)
      (M_gpu := 80) (M_wt := 70) (M_kv_base := 1)
      (H_q := 64) (H_kv := 8) (b₀ := 16) (b_q := 4) (b_s := 16) (G := 128) (α_pre := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold kvEffBits; norm_num) (by norm_num) (by norm_num)
      (by unfold kvCompRatio kvEffBits; norm_num) (by unfold maxConcSeq; norm_num)
    have hx_mean : vecMean x = 4 := by
      unfold vecMean; rw [Fin.sum_univ_three]; simp [x, e]; norm_num
    have hxs_norm : ‖xStar‖ ≤ 5 := by
      have hsq : ‖xStar‖ ^ 2 = 18 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [xStar, e]; norm_num
      nlinarith [norm_nonneg xStar]
    have hxs_mean : vecMean xStar = 0 := by
      unfold vecMean; rw [Fin.sum_univ_three]; simp [xStar, e]
    refine ⟨?_, ?_, ?_⟩
    · intro u v hu' hv'
      have hb := (hu.1.2 u v hu' hv').1
      norm_num at hb
      exact hb
    · refine ⟨?_, hu.2.1.2.1 x xStar hxs_norm hxs_mean⟩
      rw [hu.2.1.2.2 2 x, hx_mean]; norm_num
    · refine ⟨by unfold pipeEff; norm_num, by unfold pipeEff; norm_num, hu.2.2.2.1.1, hu.2.2.2.1.2⟩

end Witnesses

end TheoryLab.NNSubRiemannian
