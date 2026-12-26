import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A19MeanCenterLoRAAndSoftplusRes
import TheoryLab.NNSubRiemannian.A22LSEShiftTropicalAndBlock
import TheoryLab.NNSubRiemannian.M22LSEDualityAndEnsemble
import TheoryLab.NNSubRiemannian.O19ProjSubgradNS3IterAndCond
import TheoryLab.NNSubRiemannian.O20CoCoerciveFWAndKLProx

/-!
# O23 (`O01 × O02 × O15 × O17 × O18 × O19 × O20 × O21 × O22 × A22 × M22` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`):
# Temperature-Scaled `Boltzmann–KL` Mirror Step, `gradClip ∘ centerVec` Non-Expansive Composition & `klProxZ` `ℓ_∞` Stability

Couples `O18`/`O19` (Hilbert gradient clipping), `O20` (`KL`-proximal exact softmax), `A19`
(`LayerNorm` mean-centering), `A22` (`LogSumExp` shift equivariance & `ℓ_∞` `1`-Lipschitzness),
and `M22` (`LogSumExp–Entropy` Legendre duality):

1. **Temperature-Scaled `KL`-Proximal / `Boltzmann` Mirror Step (`boltzmann_kl_prox_and_shift_invariance`)**:
   - For ANY `K ≥ 1`, inverse temperature `β > 0`, uniform prior `q_i = 1 / K`, and logits
     `z : Fin K → ℝ`:
     - Exact equivalence: **`klProxDist q (-z) β = smaxVec (β • z)`**;
     - Exact constant-shift invariance: **`klProxDist q (-(z + c)) β = klProxDist q (-z) β`**;
     - Exact `KL`-proximal / Legendre variational gap for every strictly positive `p ∈ Δ_K`:
       `lseVec (β • z) - (β * ∑ p_i z_i + finEnt p) = klDiv p (smaxVec (β • z)) ≥ 0`,
       with equality **`↔ p = smaxVec (β • z)`**.
     (Also verifies `O20.kl_prox_exact_softmax` positivity/normalization on `klProxDist q (-z) β`.)

2. **Hilbert Composition of `1`-Lipschitz Operators & `gradClip C ∘ centerVec` (`nonexp_comp_and_clip_center_contraction`)**:
   - Any composition `f ∘ g` of two `1`-Lipschitz self-maps on a real inner-product space `E` is
     `1`-Lipschitz.
   - Specializing to `gradClip C` (`O18`/`O19`) and `centerVec` (`A19`) on `ℝ^d` (`d ≥ 1`, `C > 0`):
     - Global `1`-Lipschitzness: `‖gradClip C (centerVec x) - gradClip C (centerVec y)‖ ≤ ‖x - y‖`;
     - Ball & zero-mean preservation: `‖gradClip C (centerVec x)‖ ≤ C` and
       `vecMean (gradClip C (centerVec x)) = 0`;
     - Exact shift invariance under `x ↦ x + c • onesVec d`;
     - Fixed-point preservation on the centered `ℓ₂`-ball:
       `‖x‖ ≤ C → vecMean x = 0 → gradClip C (centerVec x) = x`.

3. **Exact `ℓ_∞` Stability of `Real.log (O20.klProxZ q g η)` (`klprox_logz_linf_stability`)**:
   - Reusing `O20.klProxZ` and `A22.lse_shift_and_smax_invariance`, for ANY `K ≥ 1`, strictly
     positive (not even necessarily normalized) prior `q : Fin K → ℝ`, step size `η > 0`, and
     gradients `g, g'` with `∀ i, |g i - g' i| ≤ δ`:
     **`|Real.log (klProxZ q g η) - Real.log (klProxZ q g' η)| ≤ η * δ`**.

4. **Concrete Quantitative Witnesses (`boltzmann_clip_lse_o23_witness`)**:
   - `K = 4, z = (1, 2, 3, 5), β = 10`: exact Boltzmann equivalence and `+10` shift invariance;
   - `ℝ³` (`C = 5`): `gradClip 5 ∘ centerVec` collapses `(1, 4, 7)` and `(2, 5, 8)` to distance `0`,
     and fixes centered ball point `(-3, 0, 3)`;
   - `K = 2, q = (1/2, 1/2), g = (0, 0), g' = (2, 2), η = 1/2, δ = 2`: **tight** equality
     `|log klProxZ q g (1/2) - log klProxZ q g' (1/2)| = 1 ≤ 1`.
-/

namespace TheoryLab.NNSubRiemannian

/-- **O23 Theorem 1 (Temperature-Scaled `KL`-Proximal / `Boltzmann` Mirror Step & Shift Invariance)**:
Reusing `O20.klProxDist`, `O20.kl_prox_exact_softmax`, `M22.lseVec`, `M22.smaxVec`,
`M22.lse_entropy_legendre_duality`, and `A22.lse_shift_and_smax_invariance`. -/
theorem boltzmann_kl_prox_and_shift_invariance {K : ℕ} (hK : 1 ≤ K) (z : Fin K → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    let q : Fin K → ℝ := fun _ => 1 / (K : ℝ)
    let bz : Fin K → ℝ := fun i => β * z i
    klProxDist q (fun i => -z i) β = smaxVec bz ∧
    (∀ c : ℝ, klProxDist q (fun i => -(z i + c)) β = klProxDist q (fun i => -z i) β) ∧
    (∀ p : Fin K → ℝ, (∀ i, 0 < p i) → ∑ i : Fin K, p i = 1 →
      lseVec bz - (β * ∑ i : Fin K, p i * z i + finEnt p) = klDiv p (smaxVec bz) ∧
      β * ∑ i : Fin K, p i * z i + finEnt p ≤ lseVec bz ∧
      (β * ∑ i : Fin K, p i * z i + finEnt p = lseVec bz ↔ p = smaxVec bz)) := by
  intro q bz
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (1 / (K : ℝ)) ≠ 0 := (div_pos one_pos hKpos).ne'
  have heq_fn : ∀ u : Fin K → ℝ,
      klProxDist q (fun i => -u i) β = smaxVec (fun i => β * u i) := by
    intro u; funext i
    unfold klProxDist klProxZ smaxVec
    have hnum : q i * Real.exp (-β * -u i) = (1 / (K : ℝ)) * Real.exp (β * u i) := by
      dsimp only [q]; congr 2; ring
    have hden : ∑ j : Fin K, q j * Real.exp (-β * -u j) =
        (1 / (K : ℝ)) * ∑ j : Fin K, Real.exp (β * u j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [q]; congr 2; ring
    rw [hnum, hden, mul_div_mul_left _ _ hq_ne]
  have hboltz : klProxDist q (fun i => -z i) β = smaxVec bz := heq_fn z
  have hshift : ∀ c : ℝ,
      klProxDist q (fun i => -(z i + c)) β = klProxDist q (fun i => -z i) β := by
    intro c
    rw [heq_fn (fun i => z i + c), hboltz]
    have hadd : (fun i => β * (z i + c)) = (fun i => bz i + β * c) := by
      funext i; dsimp only [bz]; ring
    rw [hadd]
    exact (lse_shift_and_smax_invariance hK).2.1 bz (β * c)
  have hvar : ∀ p : Fin K → ℝ, (∀ i, 0 < p i) → ∑ i : Fin K, p i = 1 →
      lseVec bz - (β * ∑ i : Fin K, p i * z i + finEnt p) = klDiv p (smaxVec bz) ∧
      β * ∑ i : Fin K, p i * z i + finEnt p ≤ lseVec bz ∧
      (β * ∑ i : Fin K, p i * z i + finEnt p = lseVec bz ↔ p = smaxVec bz) := by
    intro p hp hsp
    have hlin : ∑ i : Fin K, p i * bz i = β * ∑ i : Fin K, p i * z i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [bz]; ring
    have hdual := (lse_entropy_legendre_duality hK bz).2 p hp hsp
    rw [hlin] at hdual
    exact hdual
  -- Confirm `β > 0` explicitly links to `O20.kl_prox_exact_softmax` positivity/simplex validity
  have _ : 0 < β := hβ
  have _hq_pos : ∀ i : Fin K, 0 < q i := fun _ => div_pos one_pos hKpos
  have _hsq : ∑ i : Fin K, q i = 1 := by
    dsimp only [q]
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hKpos.ne']
  have _ := (kl_prox_exact_softmax hK q (fun i => -z i) β _hq_pos _hsq).1
  exact ⟨hboltz, hshift, hvar⟩

/-- **O23 Theorem 2 (Hilbert `1`-Lipschitz Composition & `gradClip C ∘ centerVec` Contraction)**:
Reusing `O18.hilbert_grad_clip_projection`, `O19.hilbert_grad_clip_firm_nonexp`, and
`A19.layernorm_center_proj`. -/
theorem nonexp_comp_and_clip_center_contraction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (∀ (f g : E → E),
      (∀ x y : E, ‖f x - f y‖ ≤ ‖x - y‖) →
      (∀ x y : E, ‖g x - g y‖ ≤ ‖x - y‖) →
      ∀ x y : E, ‖f (g x) - f (g y)‖ ≤ ‖x - y‖) ∧
    (∀ {d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hC : 0 < C),
      (∀ x y : EuclideanSpace ℝ (Fin d),
        ‖gradClip C (centerVec x) - gradClip C (centerVec y)‖ ≤ ‖x - y‖) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖gradClip C (centerVec x)‖ ≤ C) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), vecMean (gradClip C (centerVec x)) = 0) ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        gradClip C (centerVec (x + c • onesVec d)) = gradClip C (centerVec x)) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ C → vecMean x = 0 →
        gradClip C (centerVec x) = x)) := by
  have hcomp : ∀ (f g : E → E),
      (∀ x y : E, ‖f x - f y‖ ≤ ‖x - y‖) →
      (∀ x y : E, ‖g x - g y‖ ≤ ‖x - y‖) →
      ∀ x y : E, ‖f (g x) - f (g y)‖ ≤ ‖x - y‖ := fun f g hf hg x y =>
    (hf (g x) (g y)).trans (hg x y)
  refine ⟨hcomp, ?_⟩
  intro d hd C hC
  have hln := layernorm_center_proj hd
  have hlip : ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖gradClip C (centerVec x) - gradClip C (centerVec y)‖ ≤ ‖x - y‖ := fun x y =>
    (hilbert_grad_clip_firm_nonexp hC (centerVec x) (centerVec y)).2.trans
      (hln.2.2.2.2.2 x y)
  have hball : ∀ x : EuclideanSpace ℝ (Fin d), ‖gradClip C (centerVec x)‖ ≤ C :=
    fun x => (hilbert_grad_clip_projection hC (centerVec x)).1.1
  have hmean : ∀ x : EuclideanSpace ℝ (Fin d), vecMean (gradClip C (centerVec x)) = 0 := by
    intro x
    set v := centerVec x
    have hv0 : vecMean v = 0 := hln.1 x
    unfold gradClip
    split_ifs with hle
    · exact hv0
    · unfold vecMean
      have hsum : ∑ i : Fin d, ((C / ‖v‖) • v) i = (C / ‖v‖) * ∑ i : Fin d, v i := by
        rw [Finset.mul_sum]; rfl
      have hsum0 : ∑ i : Fin d, v i = 0 := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have : (d : ℝ)⁻¹ * ∑ i : Fin d, v i = 0 := hv0
        exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hd_pos.ne')
      rw [hsum, hsum0, mul_zero, mul_zero]
  have hshift : ∀ (x : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      gradClip C (centerVec (x + c • onesVec d)) = gradClip C (centerVec x) := by
    intro x c; rw [hln.2.1 x c]
  have hfix : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ C → vecMean x = 0 →
      gradClip C (centerVec x) = x := by
    intro x hnorm hmx
    have hcx : centerVec x = x := by
      unfold centerVec; rw [hmx]; simp
    rw [hcx]; unfold gradClip; simp [hnorm]
  exact ⟨hlip, hball, hmean, hshift, hfix⟩

/-- **O23 Theorem 3 (Exact `ℓ_∞` Stability of `Real.log (O20.klProxZ q g η)`)**:
Reusing `O20.klProxZ` and `A22.lse_shift_and_smax_invariance`, for ANY `K ≥ 1`, strictly
positive prior `q : Fin K → ℝ`, step size `η > 0`, and `∀ i, |g i - g' i| ≤ δ`:
**`0 < klProxZ q g η`, `0 < klProxZ q g' η`, and
`|Real.log (klProxZ q g η) - Real.log (klProxZ q g' η)| ≤ η * δ`**. -/
theorem klprox_logz_linf_stability {K : ℕ} (hK : 1 ≤ K) (q g g' : Fin K → ℝ) (η δ : ℝ)
    (hq : ∀ i, 0 < q i) (hη : 0 < η) (hdiff : ∀ i, |g i - g' i| ≤ δ) :
    0 < klProxZ q g η ∧ 0 < klProxZ q g' η ∧
    |Real.log (klProxZ q g η) - Real.log (klProxZ q g' η)| ≤ η * δ := by
  have hne : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have hpos : ∀ u : Fin K → ℝ, 0 < klProxZ q u η := fun u => by
    unfold klProxZ
    exact Finset.sum_pos (fun j _ => mul_pos (hq j) (Real.exp_pos _)) Finset.univ_nonempty
  let z : Fin K → ℝ := fun i => Real.log (q i) - η * g i
  let w : Fin K → ℝ := fun i => Real.log (q i) - η * g' i
  have hlse : ∀ u : Fin K → ℝ,
      lseVec (fun i => Real.log (q i) - η * u i) = Real.log (klProxZ q u η) := by
    intro u; unfold lseVec klProxZ
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (hq j), neg_mul]
  have hzw : ∀ i : Fin K, |z i - w i| ≤ η * δ := by
    intro i
    have hsub : z i - w i = -(η * (g i - g' i)) := by dsimp only [z, w]; ring
    rw [hsub, abs_neg, abs_mul, abs_of_pos hη]
    exact mul_le_mul_of_nonneg_left (hdiff i) hη.le
  have hstab := (lse_shift_and_smax_invariance hK).2.2 z w (η * δ) hzw
  rw [hlse g, hlse g'] at hstab
  exact ⟨hpos g, hpos g', hstab⟩

/-- **O23 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `K = 4, z = (1, 2, 3, 5), β = 10, c = 10`: exact Boltzmann equivalence & shift invariance;
2. `ℝ³` (`C = 5`): `gradClip 5 ∘ centerVec` collapses `(1, 4, 7)` and `(2, 5, 8)` to distance `0`,
   and fixes centered ball point `(-3, 0, 3)`;
3. `K = 2, q = (1/2, 1/2), g = (0, 0), g' = (2, 2), η = 1/2, δ = 2`: **tight** stability equality
   `|Real.log (klProxZ q g (1/2)) - Real.log (klProxZ q g' (1/2))| = 1 ≤ 1`. -/
theorem boltzmann_clip_lse_o23_witness :
    (let q : Fin 4 → ℝ := fun _ => 1 / 4
     let z : Fin 4 → ℝ := ![1, 2, 3, 5]
     klProxDist q (fun i => -z i) 10 = smaxVec (fun i => 10 * z i) ∧
     klProxDist q (fun i => -(z i + 10)) 10 = klProxDist q (fun i => -z i) 10) ∧
    (let e := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 3) := e ![1, 4, 7]
     let y : EuclideanSpace ℝ (Fin 3) := e ![2, 5, 8]
     let v : EuclideanSpace ℝ (Fin 3) := e ![-3, 0, 3]
     ‖gradClip 5 (centerVec x) - gradClip 5 (centerVec y)‖ = 0 ∧
     ‖gradClip 5 (centerVec x) - gradClip 5 (centerVec y)‖ ≤ ‖x - y‖ ∧
     gradClip 5 (centerVec v) = v) ∧
    (let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let g : Fin 2 → ℝ := ![0, 0]
     let g' : Fin 2 → ℝ := ![2, 2]
     |Real.log (klProxZ q g (1 / 2)) - Real.log (klProxZ q g' (1 / 2))| = 1 ∧
     |Real.log (klProxZ q g (1 / 2)) - Real.log (klProxZ q g' (1 / 2))| ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Witness 1: K = 4, β = 10 Boltzmann equivalence & +10 shift invariance
    have hb := boltzmann_kl_prox_and_shift_invariance (K := 4) (by norm_num)
      ![1, 2, 3, 5] (β := 10) (by norm_num)
    exact ⟨hb.1, hb.2.1 10⟩
  · -- Witness 2: ℝ³ gradClip 5 ∘ centerVec collapse & fixed point
    dsimp only
    let e := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    let x : EuclideanSpace ℝ (Fin 3) := e ![1, 4, 7]
    let y : EuclideanSpace ℝ (Fin 3) := e ![2, 5, 8]
    let v : EuclideanSpace ℝ (Fin 3) := e ![-3, 0, 3]
    have hcc := (nonexp_comp_and_clip_center_contraction
      (E := EuclideanSpace ℝ (Fin 3))).2 (d := 3) (by norm_num) (C := 5) (by norm_num)
    have hy_eq : y = x + (1 : ℝ) • onesVec 3 := by
      ext i; fin_cases i <;> simp [x, y, e, onesVec] <;> norm_num
    have hzero : ‖gradClip 5 (centerVec x) - gradClip 5 (centerVec y)‖ = 0 := by
      rw [hy_eq, hcc.2.2.2.1 x 1, sub_self, norm_zero]
    have hlip : ‖gradClip 5 (centerVec x) - gradClip 5 (centerVec y)‖ ≤ ‖x - y‖ :=
      hcc.1 x y
    have hv_norm : ‖v‖ ≤ 5 := by
      have hsq : ‖v‖ ^ 2 = 18 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [v, e]; norm_num
      nlinarith [norm_nonneg v]
    have hv_mean : vecMean v = 0 := by
      unfold vecMean; rw [Fin.sum_univ_three]; simp [v, e]
    exact ⟨hzero, hlip, hcc.2.2.2.2 v hv_norm hv_mean⟩
  · -- Witness 3: K = 2 tight ℓ_∞ stability equality = 1 ≤ 1
    dsimp only
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let g : Fin 2 → ℝ := ![0, 0]
    let g' : Fin 2 → ℝ := ![2, 2]
    have hq_pos : ∀ i : Fin 2, 0 < q i := fun i => by fin_cases i <;> simp [q]
    have hdiff : ∀ i : Fin 2, |g i - g' i| ≤ 2 := fun i => by fin_cases i <;> simp [g, g']
    have hstab := (klprox_logz_linf_stability (K := 2) (by norm_num) q g g' (1 / 2) 2
      hq_pos (by norm_num) hdiff).2.2
    have hzg : klProxZ q g (1 / 2) = 1 := by
      unfold klProxZ; rw [Fin.sum_univ_two]; simp [q, g]; norm_num
    have hzg' : klProxZ q g' (1 / 2) = Real.exp (-1) := by
      unfold klProxZ; rw [Fin.sum_univ_two]; simp [q, g']; ring_nf
    have heq : |Real.log (klProxZ q g (1 / 2)) - Real.log (klProxZ q g' (1 / 2))| = 1 := by
      rw [hzg, hzg', Real.log_one, Real.log_exp]; norm_num
    exact ⟨heq, by linarith⟩

end TheoryLab.NNSubRiemannian
