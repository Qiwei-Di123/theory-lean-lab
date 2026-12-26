import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Intervals
import TheoryLab.NNSubRiemannian.D01LongTimeDynamics

/-!
# M04 (Macroscopic Effective Theory 4): Structured Data Geometry — Neural Scaling Laws & Signal-vs-Noise Separation

Addresses the fourth foundational assumption — **structured data geometry**:
Real datasets are NOT isotropic noise; their covariance eigenvalues obey **power-law spectral decay**
(`λ_k = k^{-a}`, `a > 0`) with aligned target energy (`c_k² = k^{-b}`, `b > 1`), or **spiked
low-rank signal + isotropic noise**.

1. **First-Principles Two-Sided Neural Scaling Law (`spectral_powerlaw_scaling_law`)**:
   For the exact gradient-flow population excess loss over `M` eigenmodes:
   `L_M(t) = ∑_{k=1}^M k^{-b} * exp(-2 * k^{-a} * t)` (`a > 0`, `b > 1`),
   with exact scaling exponent `γ = (b - 1) / a > 0`:
   - **Exact Power-Law Lower Bound** (for ALL `t ≥ 1` and `M ≥ 2 ⌈t^{1/a}⌉`):
     `(4 ^ (-b) * exp (-2)) * t ^ (-(b - 1) / a) ≤ L_M(t)`;
   - **Exact Power-Law Upper Bound** (for ALL `t ≥ 1` and ALL `M : ℕ`, proved via pure telescoping
     MVT tail bound + `x^p / p! ≤ e^x` head bound, zero improper integrals!):
     `L_M(t) ≤ C_hi(a, b) * t ^ (-(b - 1) / a)`!
   Thus **`L_M(t) = Θ(t^{-(b - 1) / a})`** holds globally from first principles!

2. **Spiked Low-Rank Signal-Before-Noise Early-Stopping Separation (`spiked_signal_before_noise_window`)**:
   For spiked data with signal eigenvalue `λ_sig + λ_noise` and noise eigenvalue `λ_noise > 0`:
   whenever the signal-to-noise ratio satisfies `λ_sig / λ_noise ≥ log(1 / ε) / log(1 / (1 - δ)) - 1`
   (`0 < ε < 1`, `0 < δ < 1`), there exists an explicit training time `t > 0` where:
   - Signal residual is already learned below `ε`: `exp(-2 (λ_sig + λ_noise) t) ≤ ε`;
   - Every noise mode is simultaneously suppressed below `δ`: `1 - exp(-2 λ_noise t) ≤ δ`!

3. **Concrete Quantitative Witnesses (`scalingLaws_m04_witnesses`)**:
   - Zipfian data (`a = 1, b = 2`): exact scaling exponent `γ = 1` (`L(t) = Θ(1 / t)`);
   - Heavy-tail spectrum (`a = 2, b = 2`): exact scaling exponent `γ = 1 / 2` (`L(t) = Θ(t^{-1/2})`);
   - Concrete signal-before-noise witness (`λ_sig = 9, λ_noise = 1`, `t = 1/20`): noise growth
     `< 1/10` while signal residual `= e^{-1} < 1/2`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Power-Law Spectral Excess Loss & Elementary Telescoping Tail Bound -/

/-- Exact gradient-flow excess loss over `M` spectral data eigenmodes `k = 1, ..., M` with
eigenvalues `λ_k = k^{-a}` and target energy `c_k² = k^{-b}`. -/
noncomputable def spectralLoss (a b : ℝ) (M : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t)

/-- Elementary MVT step bound: for `b > 1` and `k ≥ 2`,
`k^{-b} ≤ ((k - 1)^{1 - b} - k^{1 - b}) / (b - 1)`. -/
lemma rpow_neg_le_sub_div {b : ℝ} (hb : 1 < b) {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) ^ (-b)) ≤
      (((k - 1 : ℕ) : ℝ) ^ (1 - b) - (k : ℝ) ^ (1 - b)) / (b - 1) := by
  have hb1 : 0 < b - 1 := by linarith
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hk_eq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
  let f : ℝ → ℝ := fun x => -(x ^ (1 - b)) / (b - 1)
  have hf_cont : ContinuousOn f (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) := by
    refine ContinuousOn.div_const ?_ (b - 1)
    refine ContinuousOn.neg ?_
    exact continuousOn_id.rpow_const fun x hx => Or.inl (lt_of_lt_of_le hk1_pos hx.1).ne'
  have hf_deriv : ∀ x ∈ Set.Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ), HasDerivAt f (x ^ (-b)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hk1_pos hx.1
    have hpow := (hasDerivAt_id x).rpow_const (p := 1 - b) (Or.inl hx_pos.ne')
    have hdiv := hpow.neg.div_const (b - 1)
    convert hdiv using 1
    have hexp : 1 - b - 1 = -b := by ring
    dsimp only [id_eq]
    rw [hexp]
    field_simp [hb1.ne']
    ring
  have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by linarith
  rcases exists_hasDerivAt_eq_slope f (fun x => x ^ (-b)) hlt hf_cont hf_deriv with
    ⟨c, hc, hslope⟩
  have hdiff : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by linarith
  rw [hdiff, div_one] at hslope
  have hc_pos : 0 < c := lt_trans hk1_pos hc.1
  have hmono : (k : ℝ) ^ (-b) ≤ c ^ (-b) := by
    rw [Real.rpow_neg (by linarith : 0 ≤ (k : ℝ)), Real.rpow_neg hc_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos b)
      (Real.rpow_le_rpow hc_pos.le hc.2.le (by linarith))
  have hf_diff : f (k : ℝ) - f ((k - 1 : ℕ) : ℝ) =
      (((k - 1 : ℕ) : ℝ) ^ (1 - b) - (k : ℝ) ^ (1 - b)) / (b - 1) := by
    dsimp only [f]; ring
  linarith

/-- Telescoping tail bound (zero improper integrals!): for `b > 1` and ANY `K ≥ 1`, `M : ℕ`,
`∑_{k ∈ [K, M]} k^{-b} ≤ (1 + 1 / (b - 1)) * K^{-(b - 1)}`. -/
theorem rpow_neg_tail_sum_le {b : ℝ} (hb : 1 < b) {K M : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc K M, ((k : ℝ) ^ (-b)) ≤
      (1 + 1 / (b - 1)) * ((K : ℝ) ^ (-(b - 1))) := by
  have hb1 : 0 < b - 1 := by linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  by_cases hKM : M < K
  · have hemp : Finset.Icc K M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · push_neg at hKM
    have hsplit : ∑ k ∈ Finset.Icc K M, ((k : ℝ) ^ (-b)) =
        ((K : ℝ) ^ (-b)) + ∑ k ∈ Finset.Icc (K + 1) M, ((k : ℝ) ^ (-b)) := by
      have hdisj : Finset.Icc K M = insert K (Finset.Icc (K + 1) M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hdisj, Finset.sum_insert (by simp)]
    have hfirst : ((K : ℝ) ^ (-b)) ≤ ((K : ℝ) ^ (-(b - 1))) := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      exact Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
    have htail : ∑ k ∈ Finset.Icc (K + 1) M, ((k : ℝ) ^ (-b)) ≤
        ((K : ℝ) ^ (-(b - 1))) / (b - 1) := by
      have htele : ∀ n : ℕ, ∑ k ∈ Finset.Icc (K + 1) (K + n), ((k : ℝ) ^ (-b)) ≤
          (((K : ℝ) ^ (1 - b)) - (((K + n : ℕ) : ℝ) ^ (1 - b))) / (b - 1) := by
        intro n
        induction n with
        | zero =>
            have hemp : Finset.Icc (K + 1) (K + 0) = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hemp, Finset.sum_empty]
            simp
        | succ n ih =>
            have hdisj : Finset.Icc (K + 1) (K + (n + 1)) =
                insert (K + n + 1) (Finset.Icc (K + 1) (K + n)) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hdisj, Finset.sum_insert (by simp)]
            have hstep := rpow_neg_le_sub_div hb (k := K + n + 1) (by omega)
            have hkm1 : K + n + 1 - 1 = K + n := by omega
            rw [hkm1] at hstep
            have hadd_eq : K + (n + 1) = K + n + 1 := by omega
            rw [hadd_eq]
            have hadd_div :
                ((((K + n : ℕ) : ℝ) ^ (1 - b) - ((K + n + 1 : ℕ) : ℝ) ^ (1 - b)) / (b - 1)) +
                (((K : ℝ) ^ (1 - b) - ((K + n : ℕ) : ℝ) ^ (1 - b)) / (b - 1)) =
                ((K : ℝ) ^ (1 - b) - ((K + n + 1 : ℕ) : ℝ) ^ (1 - b)) / (b - 1) := by ring
            linarith
      have hM := htele (M - K)
      have hKM_eq : K + (M - K) = M := by omega
      rw [hKM_eq] at hM
      have hM_nn : 0 ≤ ((M : ℝ) ^ (1 - b)) := Real.rpow_nonneg (Nat.cast_nonneg M) _
      have hexp_eq : (1 - b : ℝ) = -(b - 1) := by ring
      rw [hexp_eq] at hM hM_nn
      have hdrop : (((K : ℝ) ^ (-(b - 1))) - ((M : ℝ) ^ (-(b - 1)))) / (b - 1) ≤
          ((K : ℝ) ^ (-(b - 1))) / (b - 1) := by
        rw [div_le_div_iff_of_pos_right hb1]; linarith
      exact le_trans hM hdrop
    rw [hsplit]
    have hrhs : (1 + 1 / (b - 1)) * ((K : ℝ) ^ (-(b - 1))) =
        ((K : ℝ) ^ (-(b - 1))) + ((K : ℝ) ^ (-(b - 1))) / (b - 1) := by ring
    linarith

/-! ### 2. First-Principles Two-Sided Power-Law Neural Scaling Law `L(t) = Θ(t^{-(b-1)/a})` -/

/-- **M04 Theorem 1 (First-Principles Two-Sided Neural Scaling Law)**:
For power-law data spectrum `λ_k = k^{-a}` (`a > 0`) and target energy `c_k² = k^{-b}` (`b > 1`),
let `γ = (b - 1) / a > 0`, `p = Nat.ceil (b / a)`, and:
- `c_lo = 4 ^ (-b) * exp (-2) > 0`;
- `c_hi = ((p.factorial : ℝ) / 2 ^ p) * 2 ^ ((p : ℝ) * a - b + 1) + (1 + 1 / (b - 1)) > 0`.
Then for EVERY training time `t ≥ 1` and EVERY mode count `M : ℕ`:
1. **Universal Power-Law Upper Bound (ALL `M : ℕ`)**:
   `spectralLoss a b M t ≤ c_hi * t ^ (-γ)`;
2. **Sharp Power-Law Lower Bound (whenever `2 * ⌈t^{1/a}⌉ ≤ M`)**:
   `c_lo * t ^ (-γ) ≤ spectralLoss a b M t`! -/
theorem spectral_powerlaw_scaling_law {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    let γ : ℝ := (b - 1) / a
    let p : ℕ := Nat.ceil (b / a)
    let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
        (1 + 1 / (b - 1))
    (0 < γ ∧ 0 < c_lo ∧ 0 < c_hi) ∧
    (∀ t : ℝ, 1 ≤ t → ∀ M : ℕ, spectralLoss a b M t ≤ c_hi * t ^ (-γ)) ∧
    (∀ t : ℝ, 1 ≤ t → ∀ M : ℕ, 2 * Nat.ceil (t ^ (1 / a)) ≤ M →
      c_lo * t ^ (-γ) ≤ spectralLoss a b M t) := by
  intro γ p c_lo c_hi
  have hb1 : 0 < b - 1 := by linarith
  have hγ_pos : 0 < γ := div_pos hb1 ha
  have hclo_pos : 0 < c_lo := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.exp_pos _)
  have hchi_pos : 0 < c_hi := by
    dsimp only [c_hi]
    have hfac : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
    have h1 : 0 < ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) :=
      mul_pos (div_pos hfac (by positivity)) (Real.rpow_pos_of_pos (by norm_num) _)
    have h2 : 0 < 1 + 1 / (b - 1) := by positivity
    linarith
  have hpa_ge : b ≤ (p : ℝ) * a := by
    have hceil : b / a ≤ (p : ℝ) := Nat.le_ceil (b / a)
    exact (div_le_iff₀ ha).mp hceil
  refine ⟨⟨hγ_pos, hclo_pos, hchi_pos⟩, ?_, ?_⟩
  · -- Upper bound for ALL t ≥ 1 and ALL M : ℕ
    intro t ht M
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    set u : ℝ := t ^ (1 / a)
    have hu_ge1 : 1 ≤ u := Real.one_le_rpow ht (div_pos zero_lt_one ha).le
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
    set K : ℕ := Nat.ceil u
    have hK_ge1 : 1 ≤ K := by
      have : (1 : ℝ) ≤ (K : ℝ) := le_trans hu_ge1 (Nat.le_ceil u)
      exact_mod_cast this
    have hK_ge_u : u ≤ (K : ℝ) := Nat.le_ceil u
    have hK_le_2u : (K : ℝ) ≤ 2 * u := by
      have hlt : (K : ℝ) < u + 1 := Nat.ceil_lt_add_one hu_pos.le
      linarith
    have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le hu_pos hK_ge_u
    -- Split Finset.Icc 1 M into head (k < K) and tail (k ≥ K)
    have hsplit : spectralLoss a b M t =
        (∑ k ∈ (Finset.Icc 1 M).filter (fun k => k < K),
          ((k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t)) +
        (∑ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k < K),
          ((k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t)) := by
      unfold spectralLoss
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    -- Bound tail: k ≥ K, exp ≤ 1
    have htail : ∑ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k < K),
        ((k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t) ≤
        (1 + 1 / (b - 1)) * t ^ (-γ) := by
      have hsub : (Finset.Icc 1 M).filter (fun k => ¬ k < K) ⊆ Finset.Icc K M := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        omega
      have h1 : ∑ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k < K),
          ((k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t) ≤
          ∑ k ∈ Finset.Icc K M, ((k : ℝ) ^ (-b)) := by
        calc ∑ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k < K),
              ((k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t)
            ≤ ∑ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k < K), ((k : ℝ) ^ (-b)) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hexp : Real.exp (-2 * (k : ℝ) ^ (-a) * t) ≤ 1 := by
                rw [Real.exp_le_one_iff]
                have hnn : 0 ≤ (k : ℝ) ^ (-a) := Real.rpow_nonneg (Nat.cast_nonneg k) _
                nlinarith
              calc ((k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t)
                  ≤ ((k : ℝ) ^ (-b)) * 1 :=
                    mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (Nat.cast_nonneg k) _)
                _ = (k : ℝ) ^ (-b) := mul_one _
          _ ≤ ∑ k ∈ Finset.Icc K M, ((k : ℝ) ^ (-b)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
                Real.rpow_nonneg (Nat.cast_nonneg k) _
      have h2 := rpow_neg_tail_sum_le hb (M := M) hK_ge1
      have hK_rpow : ((K : ℝ) ^ (-(b - 1))) ≤ t ^ (-γ) := by
        have hu_rpow : u ^ (-(b - 1)) = t ^ (-γ) := by
          dsimp only [u, γ]
          rw [← Real.rpow_mul ht_pos.le]
          congr 1; ring
        rw [← hu_rpow, Real.rpow_neg hK_pos.le, Real.rpow_neg hu_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hu_pos _) (Real.rpow_le_rpow hu_pos.le hK_ge_u hb1.le)
      calc ∑ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k < K),
            ((k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t)
          ≤ ∑ k ∈ Finset.Icc K M, ((k : ℝ) ^ (-b)) := h1
        _ ≤ (1 + 1 / (b - 1)) * ((K : ℝ) ^ (-(b - 1))) := h2
        _ ≤ (1 + 1 / (b - 1)) * t ^ (-γ) :=
            mul_le_mul_of_nonneg_left hK_rpow (by positivity)
    -- Bound head: 1 ≤ k < K via x^p / p! ≤ exp(x)
    have hhead : ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k < K),
        ((k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t) ≤
        ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) * t ^ (-γ) := by
      have hterm : ∀ k ∈ (Finset.Icc 1 M).filter (fun k => k < K),
          ((k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t) ≤
            ((p.factorial : ℝ) / (2 : ℝ) ^ p) * t ^ (-(p : ℝ)) *
              ((K : ℝ) ^ ((p : ℝ) * a - b)) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk_le_K : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : k ≤ K)
        set x : ℝ := 2 * (k : ℝ) ^ (-a) * t
        have hx_pos : 0 < x := by
          dsimp only [x]; exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hk_pos _)) ht_pos
        have hexp_ge : x ^ p / (p.factorial : ℝ) ≤ Real.exp x :=
          Real.pow_div_factorial_le_exp x hx_pos.le p
        have hexp_neg_le : Real.exp (-x) ≤ (p.factorial : ℝ) / x ^ p := by
          rw [Real.exp_neg, le_div_iff₀ (pow_pos hx_pos p)]
          have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
          have hmul : x ^ p ≤ Real.exp x * (p.factorial : ℝ) := (div_le_iff₀ hfac_pos).mp hexp_ge
          have hinv := (inv_mul_le_iff₀ (Real.exp_pos x)).mpr (by linarith : x ^ p ≤ Real.exp x * (p.factorial : ℝ))
          simpa [mul_comm] using hinv
        have harg_eq : -2 * (k : ℝ) ^ (-a) * t = -x := by dsimp only [x]; ring
        rw [harg_eq]
        have hx_pow : (p.factorial : ℝ) / x ^ p =
            ((p.factorial : ℝ) / (2 : ℝ) ^ p) * t ^ (-(p : ℝ)) * (k : ℝ) ^ ((p : ℝ) * a) := by
          dsimp only [x]
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ (-a)) p,
            ← Real.rpow_mul hk_pos.le, ← Real.rpow_natCast t p,
            Real.rpow_neg ht_pos.le]
          have hka : (k : ℝ) ^ (-a * (p : ℝ)) = ((k : ℝ) ^ ((p : ℝ) * a))⁻¹ := by
            rw [← Real.rpow_neg hk_pos.le]; congr 1; ring
          rw [hka]
          have h2p : (2 : ℝ) ^ p ≠ 0 := by positivity
          have htp : t ^ (p : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
          have hkp : (k : ℝ) ^ ((p : ℝ) * a) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
          field_simp [h2p, htp, hkp]
        have hmul_k : ((k : ℝ) ^ (-b)) * ((k : ℝ) ^ ((p : ℝ) * a)) =
            (k : ℝ) ^ ((p : ℝ) * a - b) := by
          rw [← Real.rpow_add hk_pos]; congr 1; ring
        have hk_mono : (k : ℝ) ^ ((p : ℝ) * a - b) ≤ (K : ℝ) ^ ((p : ℝ) * a - b) :=
          Real.rpow_le_rpow hk_pos.le hk_le_K (by linarith)
        calc ((k : ℝ) ^ (-b)) * Real.exp (-x)
            ≤ ((k : ℝ) ^ (-b)) * ((p.factorial : ℝ) / x ^ p) :=
              mul_le_mul_of_nonneg_left hexp_neg_le (Real.rpow_nonneg hk_pos.le _)
          _ = ((p.factorial : ℝ) / (2 : ℝ) ^ p) * t ^ (-(p : ℝ)) *
                (((k : ℝ) ^ (-b)) * ((k : ℝ) ^ ((p : ℝ) * a))) := by
              rw [hx_pow]; ring
          _ = ((p.factorial : ℝ) / (2 : ℝ) ^ p) * t ^ (-(p : ℝ)) *
                ((k : ℝ) ^ ((p : ℝ) * a - b)) := by rw [hmul_k]
          _ ≤ ((p.factorial : ℝ) / (2 : ℝ) ^ p) * t ^ (-(p : ℝ)) *
                ((K : ℝ) ^ ((p : ℝ) * a - b)) := by
              have hfac_nn : 0 ≤ ((p.factorial : ℝ) / (2 : ℝ) ^ p) * t ^ (-(p : ℝ)) := by
                have : (0 : ℝ) ≤ (p.factorial : ℝ) := Nat.cast_nonneg _
                exact mul_nonneg (div_nonneg this (by positivity)) (Real.rpow_nonneg ht_pos.le _)
              exact mul_le_mul_of_nonneg_left hk_mono hfac_nn
      have hcard : (((Finset.Icc 1 M).filter (fun k => k < K)).card : ℝ) ≤ (K : ℝ) := by
        have hsub : (Finset.Icc 1 M).filter (fun k => k < K) ⊆ Finset.range K := by
          intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢; exact hk.2
        have hc := Finset.card_le_card hsub
        rw [Finset.card_range] at hc
        exact_mod_cast hc
      have hsum_le : ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k < K),
          ((k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t) ≤
          (K : ℝ) * (((p.factorial : ℝ) / (2 : ℝ) ^ p) * t ^ (-(p : ℝ)) *
            ((K : ℝ) ^ ((p : ℝ) * a - b))) := by
        calc ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k < K),
              ((k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t)
            ≤ ∑ _k ∈ (Finset.Icc 1 M).filter (fun k => k < K),
                (((p.factorial : ℝ) / (2 : ℝ) ^ p) * t ^ (-(p : ℝ)) *
                  ((K : ℝ) ^ ((p : ℝ) * a - b))) := Finset.sum_le_sum hterm
          _ = (((Finset.Icc 1 M).filter (fun k => k < K)).card : ℝ) *
                (((p.factorial : ℝ) / (2 : ℝ) ^ p) * t ^ (-(p : ℝ)) *
                  ((K : ℝ) ^ ((p : ℝ) * a - b))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K : ℝ) * (((p.factorial : ℝ) / (2 : ℝ) ^ p) * t ^ (-(p : ℝ)) *
                ((K : ℝ) ^ ((p : ℝ) * a - b))) := by
              have hnn : 0 ≤ ((p.factorial : ℝ) / (2 : ℝ) ^ p) * t ^ (-(p : ℝ)) *
                  ((K : ℝ) ^ ((p : ℝ) * a - b)) := by
                have h1 : 0 ≤ (p.factorial : ℝ) / (2 : ℝ) ^ p :=
                  div_nonneg (Nat.cast_nonneg _) (by positivity)
                exact mul_nonneg (mul_nonneg h1 (Real.rpow_nonneg ht_pos.le _))
                  (Real.rpow_nonneg hK_pos.le _)
              exact mul_le_mul_of_nonneg_right hcard hnn
      have hK_comb : (K : ℝ) * ((K : ℝ) ^ ((p : ℝ) * a - b)) =
          (K : ℝ) ^ ((p : ℝ) * a - b + 1) := by
        rw [Real.rpow_add hK_pos, Real.rpow_one, mul_comm]
      have hK_pow_le : (K : ℝ) ^ ((p : ℝ) * a - b + 1) ≤
          (2 : ℝ) ^ ((p : ℝ) * a - b + 1) * t ^ ((p : ℝ) - γ) := by
        have h1 : (K : ℝ) ^ ((p : ℝ) * a - b + 1) ≤ (2 * u) ^ ((p : ℝ) * a - b + 1) :=
          Real.rpow_le_rpow hK_pos.le hK_le_2u (by linarith)
        rw [Real.mul_rpow (by norm_num) hu_pos.le] at h1
        have hu_pow : u ^ ((p : ℝ) * a - b + 1) = t ^ ((p : ℝ) - γ) := by
          dsimp only [u, γ]
          rw [← Real.rpow_mul ht_pos.le]
          congr 1; field_simp [ha.ne']; ring
        rwa [hu_pow] at h1
      have ht_cancel : t ^ (-(p : ℝ)) * t ^ ((p : ℝ) - γ) = t ^ (-γ) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      calc ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k < K),
            ((k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t)
          ≤ ((p.factorial : ℝ) / (2 : ℝ) ^ p) * t ^ (-(p : ℝ)) *
              ((K : ℝ) * ((K : ℝ) ^ ((p : ℝ) * a - b))) := by linarith [hsum_le]
        _ = ((p.factorial : ℝ) / (2 : ℝ) ^ p) * t ^ (-(p : ℝ)) *
              ((K : ℝ) ^ ((p : ℝ) * a - b + 1)) := by rw [hK_comb]
        _ ≤ ((p.factorial : ℝ) / (2 : ℝ) ^ p) * t ^ (-(p : ℝ)) *
              ((2 : ℝ) ^ ((p : ℝ) * a - b + 1) * t ^ ((p : ℝ) - γ)) := by
            have hnn : 0 ≤ ((p.factorial : ℝ) / (2 : ℝ) ^ p) * t ^ (-(p : ℝ)) :=
              mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
                (Real.rpow_nonneg ht_pos.le _)
            exact mul_le_mul_of_nonneg_left hK_pow_le hnn
        _ = ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) *
              (t ^ (-(p : ℝ)) * t ^ ((p : ℝ) - γ)) := by ring
        _ = ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) * t ^ (-γ) := by
            rw [ht_cancel]
    rw [hsplit]
    dsimp only [c_hi]
    linarith
  · -- Sharp lower bound whenever M ≥ 2 * ⌈t^{1/a}⌉
    intro t ht M hM
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    set u : ℝ := t ^ (1 / a)
    have hu_ge1 : 1 ≤ u := Real.one_le_rpow ht (div_pos zero_lt_one ha).le
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
    set K : ℕ := Nat.ceil u
    have hK_ge_u : u ≤ (K : ℝ) := Nat.le_ceil u
    have hK_le_2u : (K : ℝ) ≤ 2 * u := by
      have hlt : (K : ℝ) < u + 1 := Nat.ceil_lt_add_one hu_pos.le
      linarith
    have hK_ge1 : 1 ≤ K := by
      have : (1 : ℝ) ≤ (K : ℝ) := le_trans hu_ge1 hK_ge_u
      exact_mod_cast this
    have hsub : Finset.Ico K (2 * K) ⊆ Finset.Icc 1 M := by
      intro k hk
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
      omega
    have hterm : ∀ k ∈ Finset.Ico K (2 * K),
        (4 : ℝ) ^ (-b) * u ^ (-b) * Real.exp (-2) ≤
          ((k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t) := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk_ge_u : u ≤ (k : ℝ) := le_trans hK_ge_u (by exact_mod_cast hk.1)
      have hk_le_4u : (k : ℝ) ≤ 4 * u := by
        have h1 : (k : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * K)
        linarith
      have hka_ge : t ≤ (k : ℝ) ^ a := by
        have h1 : u ^ a ≤ (k : ℝ) ^ a := Real.rpow_le_rpow hu_pos.le hk_ge_u ha.le
        have hua : u ^ a = t := by
          dsimp only [u]; rw [← Real.rpow_mul ht_pos.le, one_div_mul_cancel ha.ne', Real.rpow_one]
        rwa [hua] at h1
      have hka_inv : (k : ℝ) ^ (-a) * t ≤ 1 := by
        rw [Real.rpow_neg hk_pos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hk_pos a), mul_one]
        exact hka_ge
      have hexp_ge : Real.exp (-2) ≤ Real.exp (-2 * (k : ℝ) ^ (-a) * t) :=
        Real.exp_le_exp.mpr (by linarith)
      have hkb_ge : (4 : ℝ) ^ (-b) * u ^ (-b) ≤ (k : ℝ) ^ (-b) := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hu_pos.le,
          Real.rpow_neg (by positivity), Real.rpow_neg hk_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hk_pos b)
          (Real.rpow_le_rpow hk_pos.le hk_le_4u (by linarith))
      exact mul_le_mul hkb_ge hexp_ge (Real.exp_pos _).le (Real.rpow_nonneg hk_pos.le _)
    have hcard : ((Finset.Ico K (2 * K)).card : ℝ) = (K : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : 2 * K - K = K)
    have hsum_ge : (K : ℝ) * ((4 : ℝ) ^ (-b) * u ^ (-b) * Real.exp (-2)) ≤
        spectralLoss a b M t := by
      unfold spectralLoss
      calc (K : ℝ) * ((4 : ℝ) ^ (-b) * u ^ (-b) * Real.exp (-2))
          = ∑ _k ∈ Finset.Ico K (2 * K), ((4 : ℝ) ^ (-b) * u ^ (-b) * Real.exp (-2)) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ ∑ k ∈ Finset.Ico K (2 * K), ((k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t) :=
              Finset.sum_le_sum hterm
        _ ≤ ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
                mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (Real.exp_pos _).le
    have hu_comb : u * u ^ (-b) = t ^ (-γ) := by
      have h1 : u * u ^ (-b) = u ^ (1 - b) := by
        rw [sub_eq_add_neg, Real.rpow_add hu_pos, Real.rpow_one]
      rw [h1]
      dsimp only [u, γ]
      rw [← Real.rpow_mul ht_pos.le]
      congr 1; ring
    have hclo_le : c_lo * t ^ (-γ) ≤ (K : ℝ) * ((4 : ℝ) ^ (-b) * u ^ (-b) * Real.exp (-2)) := by
      have hnn : 0 ≤ (4 : ℝ) ^ (-b) * u ^ (-b) * Real.exp (-2) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hu_pos.le _))
          (Real.exp_pos _).le
      calc c_lo * t ^ (-γ)
          = (4 : ℝ) ^ (-b) * Real.exp (-2) * (u * u ^ (-b)) := by dsimp only [c_lo]; rw [hu_comb]
        _ = u * ((4 : ℝ) ^ (-b) * u ^ (-b) * Real.exp (-2)) := by ring
        _ ≤ (K : ℝ) * ((4 : ℝ) ^ (-b) * u ^ (-b) * Real.exp (-2)) :=
            mul_le_mul_of_nonneg_right hK_ge_u hnn
    exact le_trans hclo_le hsum_ge

/-! ### 3. Spiked Low-Rank Signal-Before-Noise Early-Stopping Separation -/

/-- **M04 Theorem 2 (Spiked Signal-Before-Noise Early-Stopping Window)**:
Consider spiked covariance data with signal eigenvalue `λ_sig + λ_noise` and isotropic noise
eigenvalue `λ_noise > 0` (`λ_sig > 0`). For ANY target signal tolerance `ε ∈ (0, 1)` and ANY
noise-leakage budget `δ ∈ (0, 1)`, whenever the signal-to-noise ratio satisfies:
`Real.log (1 / ε) / Real.log (1 / (1 - δ)) ≤ 1 + λ_sig / λ_noise`,
the explicit early-stopping time `t* = Real.log (1 / ε) / (2 * (λ_sig + λ_noise)) > 0` achieves:
1. Signal residual learned to exact accuracy: `exp(-2 (λ_sig + λ_noise) t*) = ε`;
2. Noise absorption simultaneously suppressed: `1 - exp(-2 λ_noise t*) ≤ δ`! -/
theorem spiked_signal_before_noise_window {lam_sig lam_noise ε δ : ℝ}
    (hsig : 0 < lam_sig) (hnoise : 0 < lam_noise)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsnr : Real.log (1 / ε) / Real.log (1 / (1 - δ)) ≤ 1 + lam_sig / lam_noise) :
    let t_star : ℝ := Real.log (1 / ε) / (2 * (lam_sig + lam_noise))
    0 < t_star ∧
    Real.exp (-2 * (lam_sig + lam_noise) * t_star) = ε ∧
    1 - Real.exp (-2 * lam_noise * t_star) ≤ δ := by
  intro t_star
  have h1mδ : 0 < 1 - δ := by linarith
  have hlogε : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hε1)
  have hlogδ : 0 < Real.log (1 / (1 - δ)) := Real.log_pos ((one_lt_div h1mδ).mpr (by linarith))
  have hsum_pos : 0 < lam_sig + lam_noise := by linarith
  have ht_pos : 0 < t_star := div_pos hlogε (by linarith)
  refine ⟨ht_pos, ?_, ?_⟩
  · have harg : -2 * (lam_sig + lam_noise) * t_star = Real.log ε := by
      dsimp only [t_star]
      rw [Real.log_div one_ne_zero hε0.ne', Real.log_one, zero_sub]
      field_simp [hsum_pos.ne']
    rw [harg, Real.exp_log hε0]
  · have hratio : 2 * lam_noise * t_star ≤ Real.log (1 / (1 - δ)) := by
      have h1 : Real.log (1 / ε) ≤ (1 + lam_sig / lam_noise) * Real.log (1 / (1 - δ)) :=
        (div_le_iff₀ hlogδ).mp hsnr
      have h2 : 1 + lam_sig / lam_noise = (lam_sig + lam_noise) / lam_noise := by
        field_simp [hnoise.ne']; ring
      rw [h2] at h1
      dsimp only [t_star]
      have hsimp : 2 * lam_noise * (Real.log (1 / ε) / (2 * (lam_sig + lam_noise))) =
          lam_noise * Real.log (1 / ε) / (lam_sig + lam_noise) := by
        field_simp [hsum_pos.ne']
      rw [hsimp, div_le_iff₀ hsum_pos]
      have hmul := mul_le_mul_of_nonneg_left h1 hnoise.le
      have hcancel : lam_noise * ((lam_sig + lam_noise) / lam_noise * Real.log (1 / (1 - δ))) =
          Real.log (1 / (1 - δ)) * (lam_sig + lam_noise) := by
        field_simp [hnoise.ne']
      linarith
    have hexp_ge : 1 - δ ≤ Real.exp (-2 * lam_noise * t_star) := by
      have hlog_eq : Real.log (1 - δ) = -Real.log (1 / (1 - δ)) := by
        rw [Real.log_div one_ne_zero h1mδ.ne', Real.log_one]; ring
      rw [← Real.exp_log h1mδ, hlog_eq]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith

/-! ### 4. Concrete Quantitative Witnesses -/

/-- **M04 Concrete Witnesses**:
1. Zipfian data (`a = 1, b = 2`): exact scaling exponent `γ = (2 - 1) / 1 = 1` (`L(t) = Θ(1/t)`);
2. Heavy-tail spectrum (`a = 2, b = 2`): exact scaling exponent `γ = (2 - 1) / 2 = 1/2` (`L(t) = Θ(t^{-1/2})`);
3. Spiked signal-before-noise (`λ_sig = 9, λ_noise = 1`, `t = 1/20`): exact signal residual
   `exp(-1)` while noise absorption `1 - exp(-1/10) ≤ 1/10`! -/
theorem scalingLaws_m04_witnesses :
    (((2 : ℝ) - 1) / 1 = 1) ∧
    (((2 : ℝ) - 1) / 2 = 1 / 2) ∧
    (Real.exp (-2 * ((9 : ℝ) + 1) * (1 / 20)) = Real.exp (-1) ∧
     1 - Real.exp (-2 * (1 : ℝ) * (1 / 20)) ≤ 1 / 10) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · congr 1; norm_num
  · have harg : -2 * (1 : ℝ) * (1 / 20) = -(1 / 10 : ℝ) := by norm_num
    rw [harg]
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]

end TheoryLab.NNSubRiemannian
