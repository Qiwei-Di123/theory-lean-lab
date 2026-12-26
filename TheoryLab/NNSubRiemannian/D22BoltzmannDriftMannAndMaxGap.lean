import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A19MeanCenterLoRAAndSoftplusRes
import TheoryLab.NNSubRiemannian.A22LSEShiftTropicalAndBlock
import TheoryLab.NNSubRiemannian.M22LSEDualityAndEnsemble
import TheoryLab.NNSubRiemannian.O20CoCoerciveFWAndKLProx
import TheoryLab.NNSubRiemannian.O23BoltzmannMirrorClipCenterAndLSEStab

/-!
# D22 (`D15 × D18 × D20 × D21 × O20 × O22 × O23 × A22 × M22` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`):
# Perturbed `Boltzmann` `KL`-Drift Stability, `Mann`-Averaged `gradClip ∘ centerVec` Mean-Damping & Temperature `Max-Gap` Concentration

Couples `O23` (`Boltzmann–KL` mirror step, `gradClip ∘ centerVec`, `klProxZ` `ℓ_∞` stability),
`A22` (`LogSumExp` tropical `max` sandwich), `M22` (`LogSumExp–Entropy` Legendre duality),
`O20` (`KL`-proximal update), and `D15` (`klDiv`):

1. **Perturbed `KL`-Proximal Update Drift (`perturbed_klprox_kl_drift`)**:
   - For ANY `K ≥ 1`, strictly positive prior `q : Fin K → ℝ` (normalization not even needed!),
     step size `η > 0`, and loss vectors `g, g'` with `∀ i, |g i - g' i| ≤ δ`:
     **`0 ≤ klDiv (klProxDist q g η) (klProxDist q g' η) ≤ 2 * η * δ`**.
2. **`Mann`-Averaged `gradClip C ∘ centerVec` Iteration (`mann_clip_center_iteration`)**:
   - For ANY `d ≥ 1`, `C > 0`, `λ ∈ (0, 1]`, define
     `T x = (1 - λ) • x + λ • gradClip C (centerVec x)`.
   - Proves global `1`-Lipschitzness, fixed-point preservation & Fejér monotonicity
     `‖T x - x_*‖ ≤ ‖x - x_*‖` for every centered ball point (`‖x_*‖ ≤ C`, `vecMean x_* = 0`),
     exact one-step mean damping `vecMean (T x) = (1 - λ) * vecMean x`, and multi-step geometric
     decay **`vecMean (T^[t] x) = (1 - λ)^t * vecMean x`**.
3. **Boltzmann Expected-Score Tropical `Max-Gap` (`boltzmann_entropy_and_max_gap`)**:
   - For ANY `K ≥ 1`, logits `z : Fin K → ℝ`, attained maximum `zMax`, and `β > 0`:
     letting `p* = smaxVec (β • z)`, proves
     `0 ≤ finEnt p* ≤ Real.log K` AND
     **`0 ≤ zMax - ∑ i, p* i * z i ≤ Real.log K / β`**.
4. **Concrete Quantitative Witnesses (`boltzmann_drift_mann_maxgap_d22_witness`)**:
   - `K = 2, q = (1/2, 1/2), g = (0, 0), g' = (2, 2), η = 1/2, δ = 2`: `0 ≤ klDiv ≤ 2`;
   - `ℝ³` (`C = 5, λ = 1/2`): `vecMean (1, 4, 7) = 4 → 2 → 1` and Fejér check against `(-3, 0, 3)`;
   - `K = 4, z = (1, 2, 3, 5), β = 10`: `0 ≤ finEnt p* ≤ log 4` and `0 ≤ 5 - ∑ p*_i z_i ≤ log 4 / 10`.
-/

namespace TheoryLab.NNSubRiemannian

/-- **D22 Theorem 1 (Perturbed `KL`-Proximal Update `KL`-Drift Stability)**:
Reusing `O20.klProxDist`, `O20.klProxZ`, `O23.klprox_logz_linf_stability`, and `D15.klDiv`. -/
theorem perturbed_klprox_kl_drift {K : ℕ} (hK : 1 ≤ K) (q g g' : Fin K → ℝ) (η δ : ℝ)
    (hq : ∀ i, 0 < q i) (hη : 0 < η) (hdiff : ∀ i, |g i - g' i| ≤ δ) :
    let p := klProxDist q g η
    let p' := klProxDist q g' η
    0 ≤ klDiv p p' ∧ klDiv p p' ≤ 2 * η * δ := by
  intro p p'
  have hstab := klprox_logz_linf_stability hK q g g' η δ hq hη hdiff
  have hZg : 0 < klProxZ q g η := hstab.1
  have hZg' : 0 < klProxZ q g' η := hstab.2.1
  have hlogZ : |Real.log (klProxZ q g η) - Real.log (klProxZ q g' η)| ≤ η * δ := hstab.2.2
  have hp_pos : ∀ i : Fin K, 0 < p i := fun i =>
    div_pos (mul_pos (hq i) (Real.exp_pos _)) hZg
  have hp'_pos : ∀ i : Fin K, 0 < p' i := fun i =>
    div_pos (mul_pos (hq i) (Real.exp_pos _)) hZg'
  have hsp : ∑ i : Fin K, p i = 1 := by
    dsimp only [p]; unfold klProxDist; rw [← Finset.sum_div]; exact div_self hZg.ne'
  have hsp' : ∑ i : Fin K, p' i = 1 := by
    dsimp only [p']; unfold klProxDist; rw [← Finset.sum_div]; exact div_self hZg'.ne'
  have hnonneg : 0 ≤ klDiv p p' := by
    have hle : ∑ i : Fin K, p i * Real.log (p' i / p i) ≤
        ∑ i : Fin K, p i * (p' i / p i - 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (hp'_pos i) (hp_pos i))) (hp_pos i).le
    have hrhs : ∑ i : Fin K, p i * (p' i / p i - 1) = 0 := by
      have hterm : ∀ i : Fin K, p i * (p' i / p i - 1) = p' i - p i := fun i => by
        rw [mul_sub, mul_div_cancel₀ _ (hp_pos i).ne', mul_one]
      calc ∑ i : Fin K, p i * (p' i / p i - 1)
          = ∑ i : Fin K, (p' i - p i) := Finset.sum_congr rfl fun i _ => hterm i
        _ = (∑ i : Fin K, p' i) - ∑ i : Fin K, p i := Finset.sum_sub_distrib _ _
        _ = 0 := by rw [hsp', hsp, sub_self]
    have hneg : ∑ i : Fin K, p i * Real.log (p' i / p i) = -klDiv p p' := by
      unfold klDiv; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_neg, ← Real.log_inv, inv_div]
    linarith
  have hptwise : ∀ i : Fin K, Real.log (p i / p' i) ≤ 2 * η * δ := by
    intro i
    have hratio : p i / p' i =
        Real.exp (-η * (g i - g' i)) * (klProxZ q g' η / klProxZ q g η) := by
      dsimp only [p, p']; unfold klProxDist
      have hqi : q i ≠ 0 := (hq i).ne'
      have hsub : -η * (g i - g' i) = (-η * g i) - (-η * g' i) := by ring
      rw [hsub, Real.exp_sub]
      field_simp [hqi, hZg.ne', hZg'.ne']
    rw [hratio, Real.log_mul (Real.exp_pos _).ne' (div_pos hZg' hZg).ne',
      Real.log_exp, Real.log_div hZg'.ne' hZg.ne']
    have h1 : -η * (g i - g' i) ≤ η * δ := by
      have : -(g i - g' i) ≤ δ := (neg_le_abs _).trans (hdiff i)
      nlinarith
    have h2 : Real.log (klProxZ q g' η) - Real.log (klProxZ q g η) ≤ η * δ := by
      have hnegZ : -(Real.log (klProxZ q g η) - Real.log (klProxZ q g' η)) ≤ η * δ :=
        (neg_le_abs _).trans hlogZ
      linarith
    linarith
  have hupper : klDiv p p' ≤ 2 * η * δ := by
    unfold klDiv
    calc ∑ i : Fin K, p i * Real.log (p i / p' i)
        ≤ ∑ i : Fin K, p i * (2 * η * δ) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hptwise i) (hp_pos i).le
      _ = (∑ i : Fin K, p i) * (2 * η * δ) := (Finset.sum_mul _ _ _).symm
      _ = 2 * η * δ := by rw [hsp, one_mul]
  exact ⟨hnonneg, hupper⟩

/-- **D22 Theorem 2 (`Mann`-Averaged `gradClip C ∘ centerVec` Iteration & Mean Damping)**:
Reusing `O23.nonexp_comp_and_clip_center_contraction`. -/
theorem mann_clip_center_iteration {d : ℕ} (hd : 1 ≤ d) {C lam : ℝ} (hC : 0 < C)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x => (1 - lam) • x + lam • gradClip C (centerVec x)
    (∀ x y : EuclideanSpace ℝ (Fin d), ‖T x - T y‖ ≤ ‖x - y‖) ∧
    (∀ xStar : EuclideanSpace ℝ (Fin d), ‖xStar‖ ≤ C → vecMean xStar = 0 → T xStar = xStar) ∧
    (∀ x xStar : EuclideanSpace ℝ (Fin d), ‖xStar‖ ≤ C → vecMean xStar = 0 →
      ‖T x - xStar‖ ≤ ‖x - xStar‖) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), vecMean (T x) = (1 - lam) * vecMean x) ∧
    (∀ (t : ℕ) (x : EuclideanSpace ℝ (Fin d)), vecMean (T^[t] x) = (1 - lam) ^ t * vecMean x) := by
  intro T
  have hcc := (nonexp_comp_and_clip_center_contraction (E := EuclideanSpace ℝ (Fin d))).2 hd hC
  have h1mlam : 0 ≤ 1 - lam := by linarith
  have hlip : ∀ x y : EuclideanSpace ℝ (Fin d), ‖T x - T y‖ ≤ ‖x - y‖ := by
    intro x y
    have hdiff : T x - T y = (1 - lam) • (x - y) +
        lam • (gradClip C (centerVec x) - gradClip C (centerVec y)) := by
      ext i; simp [T]; ring
    rw [hdiff]
    calc ‖(1 - lam) • (x - y) + lam • (gradClip C (centerVec x) - gradClip C (centerVec y))‖
        ≤ ‖(1 - lam) • (x - y)‖ +
          ‖lam • (gradClip C (centerVec x) - gradClip C (centerVec y))‖ := norm_add_le _ _
      _ = (1 - lam) * ‖x - y‖ + lam * ‖gradClip C (centerVec x) - gradClip C (centerVec y)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1mlam, Real.norm_of_nonneg hlam0.le]
      _ ≤ (1 - lam) * ‖x - y‖ + lam * ‖x - y‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcc.1 x y) hlam0.le)
      _ = ‖x - y‖ := by ring
  have hfix : ∀ xStar : EuclideanSpace ℝ (Fin d), ‖xStar‖ ≤ C → vecMean xStar = 0 →
      T xStar = xStar := by
    intro xStar hn hm
    dsimp only [T]; rw [hcc.2.2.2.2 xStar hn hm]
    ext i; simp; ring
  have hfejer : ∀ x xStar : EuclideanSpace ℝ (Fin d), ‖xStar‖ ≤ C → vecMean xStar = 0 →
      ‖T x - xStar‖ ≤ ‖x - xStar‖ := fun x xStar hn hm => by
    have := hlip x xStar
    rwa [hfix xStar hn hm] at this
  have hmean : ∀ x : EuclideanSpace ℝ (Fin d), vecMean (T x) = (1 - lam) * vecMean x := by
    intro x
    have hm0 : vecMean (gradClip C (centerVec x)) = 0 := hcc.2.2.1 x
    have hadd : vecMean (T x) = (1 - lam) * vecMean x + lam * vecMean (gradClip C (centerVec x)) := by
      unfold vecMean
      have hsum : ∑ i : Fin d, T x i =
          (1 - lam) * ∑ i : Fin d, x i + lam * ∑ i : Fin d, gradClip C (centerVec x) i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        rfl
      rw [hsum]; ring
    rw [hadd, hm0, mul_zero, add_zero]
  have hiter : ∀ (t : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      vecMean (T^[t] x) = (1 - lam) ^ t * vecMean x := by
    intro t
    induction t with
    | zero => intro x; simp
    | succ t ih =>
      intro x
      rw [Function.iterate_succ_apply', hmean, ih]; ring
  exact ⟨hlip, hfix, hfejer, hmean, hiter⟩

/-- **D22 Theorem 3 (Boltzmann Entropy Bounds & Tropical `Max-Gap` Concentration)**:
Combining `A22.lse_max_sandwich` and `M22.lse_entropy_legendre_duality`. -/
theorem boltzmann_entropy_and_max_gap {K : ℕ} (hK : 1 ≤ K) (z : Fin K → ℝ) (zMax : ℝ)
    {β : ℝ} (hβ : 0 < β) (hle : ∀ i : Fin K, z i ≤ zMax) (heq : ∃ i₀ : Fin K, z i₀ = zMax) :
    let pStar := smaxVec (fun i => β * z i)
    (0 ≤ finEnt pStar ∧ finEnt pStar ≤ Real.log K) ∧
    (0 ≤ zMax - ∑ i : Fin K, pStar i * z i ∧
      zMax - ∑ i : Fin K, pStar i * z i ≤ Real.log K / β) := by
  intro pStar
  let bz : Fin K → ℝ := fun i => β * z i
  have hdual := lse_entropy_legendre_duality hK bz
  have hp_pos : ∀ i : Fin K, 0 < pStar i := hdual.1.1
  have hsp : ∑ i : Fin K, pStar i = 1 := hdual.1.2
  have hlse_eq : β * ∑ i : Fin K, pStar i * z i + finEnt pStar = lseVec bz := by
    have h0 := (hdual.2 pStar hp_pos hsp).2.2.mpr rfl
    have hlin : ∑ i : Fin K, pStar i * bz i = β * ∑ i : Fin K, pStar i * z i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [bz]; ring
    rwa [hlin] at h0
  have hent_nonneg : 0 ≤ finEnt pStar := by
    unfold finEnt
    rw [neg_nonneg]
    refine Finset.sum_nonpos fun i _ => ?_
    have hpi_le : pStar i ≤ 1 := by
      calc pStar i ≤ ∑ j : Fin K, pStar j :=
            Finset.single_le_sum (fun j _ => (hp_pos j).le) (Finset.mem_univ i)
        _ = 1 := hsp
    have hlog_le : Real.log (pStar i) ≤ 0 := Real.log_nonpos (hp_pos i).le hpi_le
    nlinarith [hp_pos i]
  have hent_le : finEnt pStar ≤ Real.log K := by
    have h0 := (lse_entropy_legendre_duality hK (fun _ : Fin K => (0 : ℝ))).2 pStar hp_pos hsp
    have hlse0 : lseVec (fun _ : Fin K => (0 : ℝ)) = Real.log K := by
      unfold lseVec; simp [Finset.sum_const]
    have hlin0 : ∑ i : Fin K, pStar i * (0 : ℝ) = 0 := by simp
    have hbound := h0.2.1
    rw [hlse0, hlin0, zero_add] at hbound
    exact hbound
  have hgap_nonneg : 0 ≤ zMax - ∑ i : Fin K, pStar i * z i := by
    have havg : ∑ i : Fin K, pStar i * z i ≤ zMax := by
      calc ∑ i : Fin K, pStar i * z i
          ≤ ∑ i : Fin K, pStar i * zMax :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (hp_pos i).le
        _ = (∑ i : Fin K, pStar i) * zMax := (Finset.sum_mul _ _ _).symm
        _ = zMax := by rw [hsp, one_mul]
    linarith
  have hgap_le : zMax - ∑ i : Fin K, pStar i * z i ≤ Real.log K / β := by
    have hsnd := ((lse_max_sandwich hK z zMax hle heq).2 β hβ).1
    have hdiv : lseVec bz / β = ∑ i : Fin K, pStar i * z i + finEnt pStar / β := by
      rw [← hlse_eq, add_div, mul_div_cancel_left₀ _ hβ.ne']
    have hterm : finEnt pStar / β ≤ Real.log K / β :=
      div_le_div_of_nonneg_right hent_le hβ.le
    linarith
  exact ⟨⟨hent_nonneg, hent_le⟩, ⟨hgap_nonneg, hgap_le⟩⟩

/-- **D22 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `K = 2, q = (1/2, 1/2), g = (0, 0), g' = (2, 2), η = 1/2, δ = 2`: `0 ≤ klDiv ≤ 2`;
2. `ℝ³` (`C = 5, lam = 1/2`): `vecMean (1, 4, 7) = 4 → 2 → 1` and Fejér check against `(-3, 0, 3)`;
3. `K = 4, z = (1, 2, 3, 5), zMax = 5, β = 10`: `0 ≤ finEnt p* ≤ log 4` and
   `0 ≤ 5 - ∑ p*_i z_i ≤ log 4 / 10`. -/
theorem boltzmann_drift_mann_maxgap_d22_witness :
    (let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let g : Fin 2 → ℝ := ![0, 0]
     let g' : Fin 2 → ℝ := ![2, 2]
     0 ≤ klDiv (klProxDist q g (1 / 2)) (klProxDist q g' (1 / 2)) ∧
     klDiv (klProxDist q g (1 / 2)) (klProxDist q g' (1 / 2)) ≤ 2) ∧
    (let e := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 3) := e ![1, 4, 7]
     let xStar : EuclideanSpace ℝ (Fin 3) := e ![-3, 0, 3]
     let T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
       fun u => (1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • gradClip 5 (centerVec u)
     vecMean x = 4 ∧ vecMean (T x) = 2 ∧ vecMean (T^[2] x) = 1 ∧
     ‖T x - xStar‖ ≤ ‖x - xStar‖) ∧
    (let z : Fin 4 → ℝ := ![1, 2, 3, 5]
     let pStar := smaxVec (fun i => (10 : ℝ) * z i)
     (0 ≤ finEnt pStar ∧ finEnt pStar ≤ Real.log 4) ∧
     (0 ≤ 5 - ∑ i : Fin 4, pStar i * z i ∧
       5 - ∑ i : Fin 4, pStar i * z i ≤ Real.log 4 / 10)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let g : Fin 2 → ℝ := ![0, 0]
    let g' : Fin 2 → ℝ := ![2, 2]
    have hq_pos : ∀ i : Fin 2, 0 < q i := fun i => by fin_cases i <;> simp [q]
    have hdiff : ∀ i : Fin 2, |g i - g' i| ≤ 2 := fun i => by fin_cases i <;> simp [g, g']
    have hd := perturbed_klprox_kl_drift (K := 2) (by norm_num) q g g' (1 / 2) 2
      hq_pos (by norm_num) hdiff
    norm_num at hd
    exact hd
  · dsimp only
    let e := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    let x : EuclideanSpace ℝ (Fin 3) := e ![1, 4, 7]
    let xStar : EuclideanSpace ℝ (Fin 3) := e ![-3, 0, 3]
    have hm := mann_clip_center_iteration (d := 3) (by norm_num) (C := 5) (lam := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    have hx_mean : vecMean x = 4 := by
      unfold vecMean; rw [Fin.sum_univ_three]; simp [x, e]; norm_num
    have hxs_norm : ‖xStar‖ ≤ 5 := by
      have hsq : ‖xStar‖ ^ 2 = 18 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [xStar, e]; norm_num
      nlinarith [norm_nonneg xStar]
    have hxs_mean : vecMean xStar = 0 := by
      unfold vecMean; rw [Fin.sum_univ_three]; simp [xStar, e]
    refine ⟨hx_mean, ?_, ?_, hm.2.2.1 x xStar hxs_norm hxs_mean⟩
    · rw [hm.2.2.2.1 x, hx_mean]; norm_num
    · rw [hm.2.2.2.2 2 x, hx_mean]; norm_num
  · dsimp only
    let z : Fin 4 → ℝ := ![1, 2, 3, 5]
    have hle : ∀ i : Fin 4, z i ≤ 5 := fun i => by fin_cases i <;> simp [z] <;> norm_num
    have heq : ∃ i₀ : Fin 4, z i₀ = 5 := ⟨3, by simp [z]⟩
    simpa using boltzmann_entropy_and_max_gap (K := 4) (by norm_num) z 5
      (β := 10) (by norm_num) hle heq

end TheoryLab.NNSubRiemannian
