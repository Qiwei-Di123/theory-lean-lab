import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M04StructuredDataScalingLaws

/-!
# M32 (`M-4` | `M04`):
# First-Principles Spectral Emergence & Systems-Overhead Distortion for Neural Scaling Laws

Closes the open gap in `FRAMEWORK.md` **`M-4`** (*"scaling laws from prescribed power-law spectra;
open: explaining spectral emergence & separating systems accounting"*).

Instead of assuming `λ_k = k^{-a}` and `c_k² = k^{-b}` a priori (as in `M04`), we **derive** both
power laws directly from two canonical structural data-generating mechanisms, prove a sharp 3-way
phase separation against analytic/rough spectra, and separate true compute scaling from systems
overhead:

1. **Spectral Transfer Bridge to `M04` (`spectral_transfer_to_m04`)**:
   Two-sided modewise envelopes `κ_lo k^{-a} ≤ λ_k ≤ κ_hi k^{-a}` (`a > 0`) and
   `μ_lo k^{-b} ≤ c_k² ≤ μ_hi k^{-b}` (`b > 1`) lift directly into `M04.spectral_powerlaw_scaling_law`.

2. **Mechanism 1 — Hierarchical Latent Tree Covariance & Haar Eigenbasis (`hierTreeCov`)**:
   For the exact `2^L × 2^L` additive binary latent tree covariance
   `Σ_{ij} = ∑_{d=0}^L q^d · 1[anc_d(i) = anc_d(j)]` (`0 < q < 2`):
   - **Exact Haar eigendecomposition** (`hierTreeCov_haar_eigenvalue_exact`, `haarVec_orthogonal`,
     `hierTreeCov_dc_eigenvalue_exact`): every scale-`d` Haar mode (`d < L, m < 2^d`, multiplicity
     `2^d`) is an exact eigenvector with eigenvalue `λ_L(d) = ∑_{d'=d+1}^L q^{d'} 2^{L-d'}`;
   - **Emergent power-law scaling law** (`hierTree_emergent_powerlaw_scaling`): ranking modes by
     `k ↦ (Nat.log 2 k, k - 2^(Nat.log 2 k))` yields exact two-sided envelopes with **emergent
     exponents `a = log(2/q) / log 2 > 0`**, `b = log(1/s) / log 2 > 1` (for target energy `s^d`,
     `0 < s < 1/2`), and **`L_tree(t) = Θ(t^{-log(1/(2s)) / log(2/q)})`** via `M04`!

3. **Mechanism 2 — Discrete 1D Periodic Sobolev-`s` & Matérn `(I - Δ)^{-α}` Emergence**:
   - Exact Fourier eigenvalue `lapEig N k = 4 sin²(π k / N)` (`discrete_laplacian_eig_exact`);
   - Sharp Jordan two-sided bound `16 k² / N² ≤ lapEig N k ≤ 4 π² k² / N²` (`1 ≤ k ≤ N/2`);
   - **Sobolev tail decay** (`sobolev_energy_tail_bound`) and **emergent Matérn scaling law**
     (`sobolev_matern_emergent_scaling`): **`L(t) = Θ(t^{-(2s - 1)/(2α)})`** via `M04`!

4. **Sharp 3-Way Phase Separation (Failure & Separation Witnesses)**:
   - Analytic kernel `λ_k = e^{-α k}` + rough target `c_k² = k^{-b}` → **logarithmic plateau**
     `Ω((log t)^{-(b-1)})` strictly slower than every power law `t^{-γ}`
     (`exp_kernel_rough_target_log_plateau`, `log_plateau_beats_every_powerlaw`);
   - Power-law kernel `λ_k = k^{-a}` + analytic target `c_k² = e^{-β k}` → **stretched-exponential**
     decay `O(exp(-min(2, β) t^{1/(a+1)}))` (`powerlaw_kernel_analytic_target_stretched_exp`).

5. **Separating True Compute Scaling from Systems Overhead**:
   - Fixed overhead `C = cStep t + cFixed` creates an apparent flat plateau for `t ≤ cFixed/cStep`
     and recovers the true exponent `γ` for `t ≥ cFixed/cStep`
     (`fixed_overhead_apparent_plateau_and_recovery`);
   - Super-linear overhead `C = Θ(t^β)` (`β > 1`, e.g. quadratic attention/communication) strictly
     degrades the apparent exponent to `γ / β < γ` (`superlinear_overhead_degrades_exponent`).

6. **Concrete Quantitative Witness (`m32_spectral_emergence_witness`)**.
-/

open scoped BigOperators
open Filter Topology Real

namespace TheoryLab.NNSubRiemannian.M32

/-! ### 1. General Spectral Excess Loss & Transfer Bridge to `M04` -/

/-- Gradient-flow population excess loss over `M` eigenmodes with eigenvalues `lam k` and
target energies `cSq k`. -/
noncomputable def generalSpectralLoss (lam cSq : ℕ → ℝ) (M : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 M, cSq k * Real.exp (-2 * lam k * t)

/-- **M32 Theorem 1 (Spectral Transfer Bridge to `M04.spectral_powerlaw_scaling_law`)**:
Any eigen-spectrum obeying two-sided power-law envelopes `κ_lo k^{-a} ≤ lam k ≤ κ_hi k^{-a}`
and `μ_lo k^{-b} ≤ cSq k ≤ μ_hi k^{-b}` on `1 ≤ k ≤ M` inherits `M04`'s exact two-sided
neural scaling law `Θ(t^{-(b-1)/a})`. -/
theorem spectral_transfer_to_m04 {a b κ_lo κ_hi μ_lo μ_hi : ℝ} {lam cSq : ℕ → ℝ} {M : ℕ}
    (ha : 0 < a) (hb : 1 < b) (hκlo : 0 < κ_lo) (hκhi : 0 < κ_hi)
    (hμlo : 0 < μ_lo) (hμhi : 0 < μ_hi)
    (hlam_lo : ∀ k ∈ Finset.Icc 1 M, κ_lo * (k : ℝ) ^ (-a) ≤ lam k)
    (hlam_hi : ∀ k ∈ Finset.Icc 1 M, lam k ≤ κ_hi * (k : ℝ) ^ (-a))
    (hc_lo : ∀ k ∈ Finset.Icc 1 M, μ_lo * (k : ℝ) ^ (-b) ≤ cSq k)
    (hc_hi : ∀ k ∈ Finset.Icc 1 M, cSq k ≤ μ_hi * (k : ℝ) ^ (-b)) :
    let γ : ℝ := (b - 1) / a
    let p : ℕ := Nat.ceil (b / a)
    let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
        (1 + 1 / (b - 1))
    (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_lo * t →
      generalSpectralLoss lam cSq M t ≤ μ_hi * c_hi * (κ_lo * t) ^ (-γ)) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_hi * t → 2 * Nat.ceil ((κ_hi * t) ^ (1 / a)) ≤ M →
      μ_lo * c_lo * (κ_hi * t) ^ (-γ) ≤ generalSpectralLoss lam cSq M t) := by
  intro γ p c_lo c_hi
  let _ := (hκlo, hκhi)
  have hm04 := spectral_powerlaw_scaling_law ha hb
  constructor
  · intro t ht hkt
    have hsum_le : generalSpectralLoss lam cSq M t ≤ μ_hi * spectralLoss a b M (κ_lo * t) := by
      unfold generalSpectralLoss spectralLoss
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hexp : Real.exp (-2 * lam k * t) ≤ Real.exp (-2 * (k : ℝ) ^ (-a) * (κ_lo * t)) :=
        Real.exp_le_exp.mpr (by nlinarith [hlam_lo k hk])
      have hc_nn : 0 ≤ cSq k := le_trans (mul_nonneg hμlo.le (Real.rpow_nonneg (Nat.cast_nonneg k) _))
        (hc_lo k hk)
      calc cSq k * Real.exp (-2 * lam k * t)
          ≤ (μ_hi * (k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * (κ_lo * t)) :=
            mul_le_mul (hc_hi k hk) hexp (Real.exp_pos _).le
              (mul_nonneg hμhi.le (Real.rpow_nonneg (Nat.cast_nonneg k) _))
        _ = μ_hi * ((k : ℝ) ^ (-b) * Real.exp (-2 * (k : ℝ) ^ (-a) * (κ_lo * t))) := by ring
    exact hsum_le.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hm04.2.1 (κ_lo * t) hkt M) hμhi.le)
  · intro t ht hkt hM
    have hsum_ge : μ_lo * spectralLoss a b M (κ_hi * t) ≤ generalSpectralLoss lam cSq M t := by
      unfold generalSpectralLoss spectralLoss
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hexp : Real.exp (-2 * (k : ℝ) ^ (-a) * (κ_hi * t)) ≤ Real.exp (-2 * lam k * t) :=
        Real.exp_le_exp.mpr (by nlinarith [hlam_hi k hk])
      calc μ_lo * ((k : ℝ) ^ (-b) * Real.exp (-2 * (k : ℝ) ^ (-a) * (κ_hi * t)))
          = (μ_lo * (k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * (κ_hi * t)) := by ring
        _ ≤ cSq k * Real.exp (-2 * lam k * t) :=
            mul_le_mul (hc_lo k hk) hexp (Real.exp_pos _).le
              (le_trans (mul_nonneg hμlo.le (Real.rpow_nonneg (Nat.cast_nonneg k) _)) (hc_lo k hk))
    have h1 : μ_lo * c_lo * (κ_hi * t) ^ (-γ) ≤ μ_lo * spectralLoss a b M (κ_hi * t) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hm04.2.2 (κ_hi * t) hkt M hM) hμlo.le
    exact h1.trans hsum_ge

/-! ### 2. Mechanism 1: Hierarchical Latent Tree Covariance & Haar Eigenbasis -/

/-- Exact `2^L × 2^L` additive hierarchical latent tree covariance matrix:
`Σ_{ij} = ∑_{d=0}^L q^d · 1[i / 2^{L-d} = j / 2^{L-d}]`. -/
def hierTreeCov (L : ℕ) (q : ℝ) : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ :=
  fun i j => ∑ d ∈ Finset.range (L + 1),
    if i.val / 2 ^ (L - d) = j.val / 2 ^ (L - d) then q ^ d else 0

/-- Exact unnormalized Haar wavelet at depth `d < L` and node index `m < 2^d` on `2^L` leaves. -/
def haarVec (L d m : ℕ) (i : Fin (2 ^ L)) : ℝ :=
  let b := i.val / 2 ^ (L - 1 - d)
  if b = 2 * m then 1 else if b = 2 * m + 1 then -1 else 0

/-- Exact eigenvalue of `hierTreeCov L q` on every depth-`d` Haar mode (`d < L`). -/
def hierTreeEig (L d : ℕ) (q : ℝ) : ℝ :=
  ∑ d' ∈ Finset.Icc (d + 1) L, q ^ d' * (2 : ℝ) ^ (L - d')

/-- Cardinality of a dyadic block `{j : Fin (2^L) | j.val / 2^k = c}` equals `2^k` whenever
`k ≤ L` and `c < 2^(L - k)`. -/
private lemma card_dyadic_block {L k c : ℕ} (hk : k ≤ L) (hc : c < 2 ^ (L - k)) :
    (Finset.univ.filter (fun j : Fin (2 ^ L) => j.val / 2 ^ k = c)).card = 2 ^ k := by
  have hpow : 2 ^ k * 2 ^ (L - k) = 2 ^ L := by
    rw [← pow_add, show k + (L - k) = L by omega]
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  have hbij : (Finset.univ.filter (fun j : Fin (2 ^ L) => j.val / 2 ^ k = c)).card =
      (Finset.univ : Finset (Fin (2 ^ k))).card := by
    refine Finset.card_bij (fun j _ => ⟨j.val % 2 ^ k, Nat.mod_lt _ hpos⟩) ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ heq
      have hq₁ := (Finset.mem_filter.mp hj₁).2
      have hq₂ := (Finset.mem_filter.mp hj₂).2
      have hmod : j₁.val % 2 ^ k = j₂.val % 2 ^ k := congrArg Fin.val heq
      apply Fin.ext
      have hd1 := Nat.div_add_mod j₁.val (2 ^ k)
      have hd2 := Nat.div_add_mod j₂.val (2 ^ k)
      rw [← hd1, ← hd2, hq₁, hq₂, hmod]
    · intro r _
      have hlt : c * 2 ^ k + r.val < 2 ^ L := by
        have h1 : (c + 1) * 2 ^ k ≤ 2 ^ (L - k) * 2 ^ k := Nat.mul_le_mul_right _ hc
        have h2 : c * 2 ^ k + r.val < (c + 1) * 2 ^ k := by nlinarith [r.isLt]
        have h3 : 2 ^ (L - k) * 2 ^ k = 2 ^ L := by rw [mul_comm]; exact hpow
        omega
      refine ⟨⟨c * 2 ^ k + r.val, hlt⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only
        rw [mul_comm c (2 ^ k), Nat.mul_add_div hpos, Nat.div_eq_of_lt r.isLt, add_zero]
      · apply Fin.ext
        dsimp only
        rw [mul_comm c (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Fine-block constancy: on any depth-`d'` block with `d + 1 ≤ d' ≤ L`, `haarVec L d m` is constant. -/
private lemma haarVec_eq_of_same_block {L d m d' : ℕ} (hd' : d + 1 ≤ d') (hd'L : d' ≤ L)
    {i j : Fin (2 ^ L)} (hsame : i.val / 2 ^ (L - d') = j.val / 2 ^ (L - d')) :
    haarVec L d m i = haarVec L d m j := by
  have hmul : 2 ^ (L - 1 - d) = 2 ^ (L - d') * 2 ^ (d' - 1 - d) := by
    rw [← pow_add, show L - d' + (d' - 1 - d) = L - 1 - d by omega]
  have hb : i.val / 2 ^ (L - 1 - d) = j.val / 2 ^ (L - 1 - d) := by
    rw [hmul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hsame]
  unfold haarVec; simp [hb]

/-- Relation between coarse block index `x / 2^{L - d'}` and half-block index `x / 2^{L - 1 - d}`. -/
private lemma block_idx_of_half {L d d' : ℕ} (hd : d < L) (hd' : d' ≤ d) (x : ℕ) :
    x / 2 ^ (L - d') = (x / 2 ^ (L - 1 - d)) / 2 ^ (d + 1 - d') := by
  rw [Nat.div_div_eq_div_mul, ← pow_add, show L - 1 - d + (d + 1 - d') = L - d' by omega]

/-- Sum of `haarVec L d m` over a coarse depth-`d'` block (`d' ≤ d`) is identically `0`. -/
private lemma sum_haarVec_coarse_block {L d m d' c : ℕ} (hd : d < L) (hd' : d' ≤ d)
    (hm : m < 2 ^ d) :
    ∑ j : Fin (2 ^ L),
      (if c = j.val / 2 ^ (L - d') then haarVec L d m j else 0) = 0 := by
  have htwo_dvd : 2 * m / 2 ^ (d + 1 - d') = (2 * m + 1) / 2 ^ (d + 1 - d') := by
    set s := d - d'
    have hpow : 2 ^ (d + 1 - d') = 2 * 2 ^ s := by
      rw [show d + 1 - d' = s + 1 by omega, pow_succ']
    have hpos : 0 < 2 ^ s := pow_pos (by norm_num) s
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 1
    omega
  have hrewrite : ∀ j : Fin (2 ^ L),
      (if c = j.val / 2 ^ (L - d') then haarVec L d m j else 0) =
      (if c = 2 * m / 2 ^ (d + 1 - d') then
        ((if j.val / 2 ^ (L - 1 - d) = 2 * m then (1 : ℝ) else 0) -
         (if j.val / 2 ^ (L - 1 - d) = 2 * m + 1 then (1 : ℝ) else 0))
       else 0) := fun j => by
    have hrel := block_idx_of_half hd hd' j.val
    unfold haarVec
    by_cases h0 : j.val / 2 ^ (L - 1 - d) = 2 * m
    · rw [hrel, h0]; simp
    · by_cases h1 : j.val / 2 ^ (L - 1 - d) = 2 * m + 1
      · rw [hrel, h1, ← htwo_dvd]; simp
      · simp [h0, h1]
  simp_rw [hrewrite]
  by_cases hc : c = 2 * m / 2 ^ (d + 1 - d')
  · simp only [hc, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const,
      nsmul_eq_mul, mul_one, mul_zero, add_zero]
    have hsub : L - (L - 1 - d) = d + 1 := by omega
    have hlt0 : 2 * m < 2 ^ (L - (L - 1 - d)) := by rw [hsub, pow_succ']; omega
    have hlt1 : 2 * m + 1 < 2 ^ (L - (L - 1 - d)) := by rw [hsub, pow_succ']; omega
    rw [card_dyadic_block (by omega : L - 1 - d ≤ L) hlt0,
        card_dyadic_block (by omega : L - 1 - d ≤ L) hlt1, sub_self]
  · simp [hc]

/-- **M32 Theorem 2a (Exact Haar Eigendecomposition of `hierTreeCov L q`)**:
For ALL `L : ℕ`, `q : ℝ`, `d < L`, `m < 2^d`, and `i : Fin (2^L)`:
1. `haarVec L d m` is an exact eigenvector of `hierTreeCov L q` with eigenvalue
   `hierTreeEig L d q = ∑_{d'=d+1}^L q^{d'} 2^{L - d'}`;
2. The constant DC vector `1` is an exact eigenvector with eigenvalue
   `∑_{d'=0}^L q^{d'} 2^{L - d'}`. -/
theorem hierTreeCov_haar_eigenvalue_exact (L : ℕ) (q : ℝ) {d m : ℕ}
    (hd : d < L) (hm : m < 2 ^ d) :
    ((hierTreeCov L q).mulVec (haarVec L d m) = fun i => hierTreeEig L d q * haarVec L d m i) ∧
    ((hierTreeCov L q).mulVec (fun _ => (1 : ℝ)) =
      fun _ => ∑ d' ∈ Finset.range (L + 1), q ^ d' * (2 : ℝ) ^ (L - d')) := by
  constructor
  · funext i
    simp only [Matrix.mulVec, dotProduct, hierTreeCov, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ d' ∈ Finset.range (L + 1),
        (∑ j : Fin (2 ^ L),
          (if i.val / 2 ^ (L - d') = j.val / 2 ^ (L - d') then q ^ d' else 0) * haarVec L d m j) =
        if d + 1 ≤ d' then q ^ d' * (2 : ℝ) ^ (L - d') * haarVec L d m i else 0 := by
      intro d' hd'
      have hd'L : d' ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd')
      have hfactor :
          (∑ j : Fin (2 ^ L),
            (if i.val / 2 ^ (L - d') = j.val / 2 ^ (L - d') then q ^ d' else 0) * haarVec L d m j) =
          q ^ d' * ∑ j : Fin (2 ^ L),
            (if i.val / 2 ^ (L - d') = j.val / 2 ^ (L - d') then haarVec L d m j else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hfactor]
      by_cases hge : d + 1 ≤ d'
      · simp only [hge, ↓reduceIte]
        have hconst :
            (∑ j : Fin (2 ^ L),
              (if i.val / 2 ^ (L - d') = j.val / 2 ^ (L - d') then haarVec L d m j else 0)) =
            ∑ j : Fin (2 ^ L),
              (if j.val / 2 ^ (L - d') = i.val / 2 ^ (L - d') then haarVec L d m i else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hs : i.val / 2 ^ (L - d') = j.val / 2 ^ (L - d')
          · simp [hs, haarVec_eq_of_same_block hge hd'L hs]
          · simp [hs, Ne.symm hs]
        rw [hconst, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_zero, add_zero, nsmul_eq_mul]
        have hlt_c : i.val / 2 ^ (L - d') < 2 ^ (L - (L - d')) := by
          rw [show L - (L - d') = d' by omega]
          have hi_lt : i.val < 2 ^ (L - d') * 2 ^ d' := by
            rw [← pow_add, show L - d' + d' = L by omega]; exact i.isLt
          exact Nat.div_lt_of_lt_mul hi_lt
        rw [card_dyadic_block (by omega : L - d' ≤ L) hlt_c]
        push_cast; ring
      · simp only [hge, ↓reduceIte]
        rw [sum_haarVec_coarse_block hd (by omega : d' ≤ d) hm, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    unfold hierTreeEig
    rw [Finset.sum_mul]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (L + 1)).filter (fun d' => d + 1 ≤ d') = Finset.Icc (d + 1) L := by
      ext d'; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hfilt]
  · funext i
    simp only [Matrix.mulVec, dotProduct, mul_one, hierTreeCov]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d' hd' => ?_
    have hd'L : d' ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd')
    have hconst : (∑ j : Fin (2 ^ L),
        if i.val / 2 ^ (L - d') = j.val / 2 ^ (L - d') then q ^ d' else 0) =
        ∑ j : Fin (2 ^ L),
          if j.val / 2 ^ (L - d') = i.val / 2 ^ (L - d') then q ^ d' else 0 :=
      Finset.sum_congr rfl fun j _ => by by_cases hs : i.val / 2 ^ (L - d') = j.val / 2 ^ (L - d') <;> simp [hs, Ne.symm]
    rw [hconst, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_zero, add_zero, nsmul_eq_mul]
    have hlt_c : i.val / 2 ^ (L - d') < 2 ^ (L - (L - d')) := by
      rw [show L - (L - d') = d' by omega]
      have hi_lt : i.val < 2 ^ (L - d') * 2 ^ d' := by
        rw [← pow_add, show L - d' + d' = L by omega]; exact i.isLt
      exact Nat.div_lt_of_lt_mul hi_lt
    rw [card_dyadic_block (by omega : L - d' ≤ L) hlt_c]
    push_cast; ring

/-- **M32 Theorem 2b (Exact Orthogonality & Norms of the Haar Eigenbasis)**:
1. Every Haar vector is orthogonal to the DC vector `1`;
2. `‖haarVec L d m‖₂² = 2^{L - d}`;
3. Any two distinct Haar vectors `(d₁, m₁) ≠ (d₂, m₂)` are strictly orthogonal! -/
theorem haarVec_orthogonal {L d₁ m₁ d₂ m₂ : ℕ}
    (hd₁ : d₁ < L) (hm₁ : m₁ < 2 ^ d₁) (hd₂ : d₂ < L) (hm₂ : m₂ < 2 ^ d₂) :
    (∑ i : Fin (2 ^ L), haarVec L d₁ m₁ i = 0) ∧
    (∑ i : Fin (2 ^ L), haarVec L d₁ m₁ i * haarVec L d₂ m₂ i =
      if d₁ = d₂ ∧ m₁ = m₂ then (2 : ℝ) ^ (L - d₁) else 0) := by
  have hzero_dc : ∑ i : Fin (2 ^ L), haarVec L d₁ m₁ i = 0 := by
    have h := sum_haarVec_coarse_block (L := L) (d := d₁) (m := m₁) (d' := 0) (c := 0)
      hd₁ (Nat.zero_le _) hm₁
    refine (Finset.sum_congr rfl fun j _ => ?_).trans h
    simp [Nat.div_eq_of_lt j.isLt]
  refine ⟨hzero_dc, ?_⟩
  by_cases hdeq : d₁ = d₂
  · subst hdeq
    by_cases hmeq : m₁ = m₂
    · subst hmeq
      simp only [and_self, ↓reduceIte]
      have hsq : ∀ i : Fin (2 ^ L),
          haarVec L d₁ m₁ i * haarVec L d₁ m₁ i =
            (if i.val / 2 ^ (L - 1 - d₁) = 2 * m₁ then (1 : ℝ) else 0) +
            (if i.val / 2 ^ (L - 1 - d₁) = 2 * m₁ + 1 then (1 : ℝ) else 0) := fun i => by
        unfold haarVec; dsimp only
        by_cases h0 : i.val / 2 ^ (L - 1 - d₁) = 2 * m₁
        · simp [h0]
        · by_cases h1 : i.val / 2 ^ (L - 1 - d₁) = 2 * m₁ + 1 <;> simp [h0, h1]
      simp_rw [hsq]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
      have hsub : L - (L - 1 - d₁) = d₁ + 1 := by omega
      have hlt0 : 2 * m₁ < 2 ^ (L - (L - 1 - d₁)) := by rw [hsub, pow_succ']; omega
      have hlt1 : 2 * m₁ + 1 < 2 ^ (L - (L - 1 - d₁)) := by rw [hsub, pow_succ']; omega
      rw [card_dyadic_block (by omega : L - 1 - d₁ ≤ L) hlt0,
          card_dyadic_block (by omega : L - 1 - d₁ ≤ L) hlt1]
      have hpow_eq : 2 ^ (L - d₁) = 2 ^ (L - 1 - d₁) + 2 ^ (L - 1 - d₁) := by
        rw [show L - d₁ = (L - 1 - d₁) + 1 by omega, pow_succ']; omega
      exact_mod_cast hpow_eq.symm
    · simp only [hmeq, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      unfold haarVec; dsimp only
      split_ifs <;> first | ring | omega
  · simp only [hdeq, false_and, ↓reduceIte]
    have horth_lt : ∀ {a ma b mb : ℕ}, a < b → b < L → ma < 2 ^ a → mb < 2 ^ b →
        ∑ i : Fin (2 ^ L), haarVec L a ma i * haarVec L b mb i = 0 := by
      intro a ma b mb hab hb hma hmb
      have hc_eq : ∀ i : Fin (2 ^ L), haarVec L b mb i ≠ 0 →
          i.val / 2 ^ (L - b) = mb := fun i hne => by
        have hrel := block_idx_of_half hb le_rfl i.val
        rw [show b + 1 - b = 1 by omega, pow_one] at hrel
        unfold haarVec at hne; dsimp only at hne
        split_ifs at hne with h0 h1
        · rw [hrel, h0]; omega
        · rw [hrel, h1]; omega
        · exact absurd rfl hne
      let i₀ : Fin (2 ^ L) := ⟨mb * 2 ^ (L - b), by
        have := Nat.mul_lt_mul_of_pos_right hmb (pow_pos (by norm_num : 0 < 2) (L - b))
        rwa [← pow_add, show b + (L - b) = L by omega] at this⟩
      have hi₀_blk : i₀.val / 2 ^ (L - b) = mb := by
        dsimp only [i₀]; exact Nat.mul_div_cancel mb (pow_pos (by norm_num) _)
      have hfac : (∑ i : Fin (2 ^ L), haarVec L a ma i * haarVec L b mb i) =
          haarVec L a ma i₀ * ∑ i : Fin (2 ^ L), haarVec L b mb i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hne : haarVec L b mb i = 0
        · simp [hne]
        · have hsame : i.val / 2 ^ (L - b) = i₀.val / 2 ^ (L - b) := by
            rw [hc_eq i hne, hi₀_blk]
          rw [haarVec_eq_of_same_block (by omega : a + 1 ≤ b) hb.le hsame]
      have hsum_b : ∑ i : Fin (2 ^ L), haarVec L b mb i = 0 := by
        have h := sum_haarVec_coarse_block (L := L) (d := b) (m := mb) (d' := 0) (c := 0)
          hb (Nat.zero_le _) hmb
        refine (Finset.sum_congr rfl fun j _ => ?_).trans h
        simp [Nat.div_eq_of_lt j.isLt]
      rw [hfac, hsum_b, mul_zero]
    rcases lt_or_gt_of_ne hdeq with h | h
    · exact horth_lt h hd₂ hm₁ hm₂
    · simpa [mul_comm] using horth_lt h hd₁ hm₂ hm₁

/-- **M32 Theorem 2c (Emergent Power-Law Neural Scaling Law From Hierarchical Latent Trees)**:
With normalized hierarchical latent tree covariance `2^{-L} · hierTreeCov L q` (`0 < q < 2`),
Haar modes ordered by rank `k ∈ {1, ..., 2^L - 1}` (`d(k) = Nat.log 2 k`), and hierarchical target
energy `s^{d(k)}` (`0 < s < 1/2`), **NO** power-law spectrum is assumed — instead `M04`'s scaling law
**emerges** with exact exponents
- `a = log(2 / q) / log 2 > 0`,
- `b = log(1 / s) / log 2 > 1`,
- **`γ_tree = (b - 1) / a = log(1 / (2 s)) / log(2 / q) > 0`**! -/
theorem hierTree_emergent_powerlaw_scaling {L : ℕ} {q s : ℝ}
    (hq0 : 0 < q) (hq2 : q < 2) (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    let r : ℝ := q / 2
    let a : ℝ := Real.log (2 / q) / Real.log 2
    let b : ℝ := Real.log (1 / s) / Real.log 2
    let γ : ℝ := Real.log (1 / (2 * s)) / Real.log (2 / q)
    let lam : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ L * hierTreeEig L (Nat.log 2 k) q
    let cSq : ℕ → ℝ := fun k => s ^ Nat.log 2 k
    let p : ℕ := Nat.ceil (b / a)
    let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
        (1 + 1 / (b - 1))
    (0 < a ∧ 1 < b ∧ γ = (b - 1) / a) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ r * t →
      generalSpectralLoss lam cSq (2 ^ L - 1) t ≤ s⁻¹ * c_hi * (r * t) ^ (-γ)) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ (1 / (1 - r)) * t →
      2 * Nat.ceil (((1 / (1 - r)) * t) ^ (1 / a)) ≤ 2 ^ L - 1 →
      c_lo * ((1 / (1 - r)) * t) ^ (-γ) ≤ generalSpectralLoss lam cSq (2 ^ L - 1) t) := by
  intro r a b γ lam cSq p c_lo c_hi
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2q_gt1 : 1 < 2 / q := by rw [one_lt_div hq0]; exact hq2
  have hlog2q : 0 < Real.log (2 / q) := Real.log_pos h2q_gt1
  have h1s_gt2 : 2 < 1 / s := by rw [lt_div_iff₀ hs0]; linarith
  have ha_pos : 0 < a := div_pos hlog2q hlog2
  have hb_gt1 : 1 < b := by
    dsimp only [b]; rw [one_lt_div hlog2]
    exact Real.log_lt_log (by norm_num) h1s_gt2
  have hγ_eq : γ = (b - 1) / a := by
    dsimp only [γ, a, b]
    have hnum : Real.log (1 / s) / Real.log 2 - 1 = Real.log (1 / (2 * s)) / Real.log 2 := by
      rw [show (1 : ℝ) = Real.log 2 / Real.log 2 by field_simp [hlog2.ne'], ← sub_div,
        ← Real.log_div (by positivity) (by norm_num)]
      congr 2; field_simp [hs0.ne']
    rw [hnum, div_div_div_cancel_right₀ hlog2.ne']
  have hpow2_r : ∀ d : ℕ, r ^ d = ((2 : ℝ) ^ d) ^ (-a) := fun d => by
    have hbase : r = (2 : ℝ) ^ (-a) := by
      dsimp only [r, a]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        show Real.log 2 * -(Real.log (2 / q) / Real.log 2) = -Real.log (2 / q) by
          field_simp [hlog2.ne'],
        Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hq0.ne']
    rw [hbase, ← Real.rpow_natCast ((2 : ℝ) ^ (-a)) d, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hpow2_s : ∀ d : ℕ, s ^ d = ((2 : ℝ) ^ d) ^ (-b) := fun d => by
    have hbase : s = (2 : ℝ) ^ (-b) := by
      dsimp only [b]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        show Real.log 2 * -(Real.log (1 / s) / Real.log 2) = -Real.log (1 / s) by
          field_simp [hlog2.ne'],
        Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hs0.ne']
    rw [hbase, ← Real.rpow_natCast ((2 : ℝ) ^ (-b)) d, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hlam_env : ∀ k ∈ Finset.Icc (1 : ℕ) (2 ^ L - 1),
      r * (k : ℝ) ^ (-a) ≤ lam k ∧ lam k ≤ (1 / (1 - r)) * (k : ℝ) ^ (-a) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_hi : k ≤ 2 ^ L - 1 := (Finset.mem_Icc.mp hk).2
    set d := Nat.log 2 k
    have hdL : d < L := by
      by_contra hge; push_neg at hge
      have h1 : 2 ^ L ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hge
      have h2 : 2 ^ d ≤ k := Nat.pow_log_le_self 2 (by omega)
      omega
    have h2d_le : (2 : ℝ) ^ d ≤ (k : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hk_lt : (k : ℝ) ≤ 2 * (2 : ℝ) ^ d := by
      have hnat : k < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
      rw [pow_succ'] at hnat
      exact_mod_cast hnat.le
    have hlam_eq : lam k = ∑ d' ∈ Finset.Icc (d + 1) L, r ^ d' := by
      dsimp only [lam, hierTreeEig]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d' hd' => ?_
      have hd'L : d' ≤ L := (Finset.mem_Icc.mp hd').2
      dsimp only [r]
      have hpow : (2 : ℝ)⁻¹ ^ L * (2 : ℝ) ^ (L - d') = (2 : ℝ)⁻¹ ^ d' := by
        rw [show (2 : ℝ)⁻¹ ^ L = (2 : ℝ)⁻¹ ^ d' * (2 : ℝ)⁻¹ ^ (L - d') by
              rw [← pow_add, show d' + (L - d') = L by omega],
            mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]
      rw [show (2 : ℝ)⁻¹ ^ L * (q ^ d' * (2 : ℝ) ^ (L - d')) =
        q ^ d' * ((2 : ℝ)⁻¹ ^ L * (2 : ℝ) ^ (L - d')) by ring, hpow, ← mul_pow, ← div_eq_mul_inv]
    have hsum_lo : r ^ (d + 1) ≤ lam k := by
      rw [hlam_eq]
      exact Finset.single_le_sum (fun d' _ => pow_nonneg hr0.le d')
        (Finset.mem_Icc.mpr ⟨le_rfl, hdL⟩)
    have hsum_hi : lam k ≤ r ^ (d + 1) / (1 - r) := by
      rw [hlam_eq]
      have htele : ∀ n : ℕ, ∑ d' ∈ Finset.Icc (d + 1) (d + 1 + n), r ^ d' ≤
          r ^ (d + 1) / (1 - r) := by
        intro n
        have hmul : (1 - r) * ∑ d' ∈ Finset.Icc (d + 1) (d + 1 + n), r ^ d' =
            r ^ (d + 1) - r ^ (d + 1 + n + 1) := by
          induction n with
          | zero =>
            simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]; ring
          | succ n ih =>
            have hdisj : Finset.Icc (d + 1) (d + 1 + (n + 1)) =
                insert (d + 1 + n + 1) (Finset.Icc (d + 1) (d + 1 + n)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hdisj, Finset.sum_insert (by simp), mul_add, ih]
            ring
        rw [le_div_iff₀ (by linarith : 0 < 1 - r)]
        linarith [pow_nonneg hr0.le (d + 1 + n + 1)]
      have h := htele (L - (d + 1))
      rwa [show d + 1 + (L - (d + 1)) = L by omega] at h
    have hrd_lo : (k : ℝ) ^ (-a) ≤ r ^ d := by
      rw [hpow2_r d, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) a)
        (Real.rpow_le_rpow (by positivity) h2d_le ha_pos.le)
    have hrd_hi : r ^ d ≤ r⁻¹ * (k : ℝ) ^ (-a) := by
      have h2a : (2 : ℝ) ^ a = r⁻¹ := by
        dsimp only [r, a]
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          show Real.log 2 * (Real.log (2 / q) / Real.log 2) = Real.log (2 / q) by
            field_simp [hlog2.ne'],
          Real.exp_log (by positivity)]
        field_simp [hq0.ne']
      rw [hpow2_r d, ← h2a]
      have hdiv : (k : ℝ) / 2 ≤ (2 : ℝ) ^ d := by linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      calc ((2 : ℝ) ^ d) ^ (-a)
          ≤ ((k : ℝ) / 2) ^ (-a) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) a)
              (Real.rpow_le_rpow (by positivity) hdiv ha_pos.le)
        _ = (k : ℝ) ^ (-a) / (2 : ℝ) ^ (-a) := Real.div_rpow hk_pos.le (by norm_num) (-a)
        _ = (2 : ℝ) ^ a * (k : ℝ) ^ (-a) := by
            rw [show (2 : ℝ) ^ (-a) = ((2 : ℝ) ^ a)⁻¹ from Real.rpow_neg (by norm_num) a,
              div_inv_eq_mul, mul_comm]
    constructor
    · calc r * (k : ℝ) ^ (-a) ≤ r * r ^ d := mul_le_mul_of_nonneg_left hrd_lo hr0.le
        _ = r ^ (d + 1) := by rw [pow_succ']
        _ ≤ lam k := hsum_lo
    · calc lam k ≤ r ^ (d + 1) / (1 - r) := hsum_hi
        _ = (r * r ^ d) / (1 - r) := by rw [pow_succ']
        _ ≤ (r * (r⁻¹ * (k : ℝ) ^ (-a))) / (1 - r) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrd_hi hr0.le) (by linarith)
        _ = (1 / (1 - r)) * (k : ℝ) ^ (-a) := by field_simp [hr0.ne']
  have hc_env : ∀ k ∈ Finset.Icc (1 : ℕ) (2 ^ L - 1),
      1 * (k : ℝ) ^ (-b) ≤ cSq k ∧ cSq k ≤ s⁻¹ * (k : ℝ) ^ (-b) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    set d := Nat.log 2 k
    have h2d_le : (2 : ℝ) ^ d ≤ (k : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hk_lt : (k : ℝ) ≤ 2 * (2 : ℝ) ^ d := by
      have hnat : k < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
      rw [pow_succ'] at hnat
      exact_mod_cast hnat.le
    have h2b : (2 : ℝ) ^ b = s⁻¹ := by
      dsimp only [b]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        show Real.log 2 * (Real.log (1 / s) / Real.log 2) = Real.log (1 / s) by
          field_simp [hlog2.ne'],
        Real.exp_log (by positivity), one_div]
    constructor
    · rw [one_mul]; dsimp only [cSq]; rw [hpow2_s d]
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) b)
        (Real.rpow_le_rpow (by positivity) h2d_le (by linarith))
    · dsimp only [cSq]; rw [hpow2_s d, ← h2b]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      calc ((2 : ℝ) ^ d) ^ (-b)
          ≤ ((k : ℝ) / 2) ^ (-b) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) b)
              (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
        _ = (k : ℝ) ^ (-b) / (2 : ℝ) ^ (-b) := Real.div_rpow hk_pos.le (by norm_num) (-b)
        _ = (2 : ℝ) ^ b * (k : ℝ) ^ (-b) := by
            rw [show (2 : ℝ) ^ (-b) = ((2 : ℝ) ^ b)⁻¹ from Real.rpow_neg (by norm_num) b,
              div_inv_eq_mul, mul_comm]
  have htr := spectral_transfer_to_m04 ha_pos hb_gt1 hr0 (div_pos one_pos (by linarith))
    one_pos (inv_pos.mpr hs0)
    (fun k hk => (hlam_env k hk).1) (fun k hk => (hlam_env k hk).2)
    (fun k hk => (hc_env k hk).1) (fun k hk => (hc_env k hk).2)
  refine ⟨⟨ha_pos, hb_gt1, hγ_eq⟩, ?_, ?_⟩
  · intro t ht hrt
    have h := htr.1 t ht hrt
    rwa [← hγ_eq] at h
  · intro t ht hrt hM
    have h := htr.2 t ht hrt hM
    rwa [one_mul, ← hγ_eq] at h

/-! ### 3. Mechanism 2: Discrete 1D Periodic Sobolev-`s` & Matérn `(I - Δ)^{-α}` Emergence -/

/-- Exact discrete 1D periodic graph Laplacian eigenvalue on Fourier mode `k` of length `N`. -/
noncomputable def lapEig (N k : ℕ) : ℝ :=
  4 * Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) ^ 2

/-- **M32 Theorem 3a (Exact Discrete Laplacian Eigenvalue)**:
`(2 - e^{-2πik/N} - e^{2πik/N}) = 4 sin²(πk/N)` for ALL `N ≥ 1, k, x : ℤ`. -/
theorem discrete_laplacian_eig_exact {N : ℕ} (hN : 1 ≤ N) (k x : ℤ) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
    2 * ω ^ x - ω ^ (x - 1) - ω ^ (x + 1) = (lapEig N k.natAbs : ℂ) * ω ^ x := by
  intro ω
  have hθ : (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) =
      (2 * ((Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
  have hω_inv : ω⁻¹ = Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))) :=
    (Complex.exp_neg _).symm
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  have hfac : 2 * ω ^ x - ω ^ (x - 1) - ω ^ (x + 1) = (2 - ω⁻¹ - ω) * ω ^ x := by
    rw [show x - 1 = x + (-1) by ring, zpow_add₀ hω_ne, zpow_neg_one, zpow_add_one₀ hω_ne]
    ring
  rw [hfac]; congr 1
  rw [hω_inv]
  dsimp only [ω]
  rw [hθ, Complex.exp_mul_I, show -(2 * ((Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      (-(2 * ((Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ))) * Complex.I by ring, Complex.exp_mul_I]
  rw [Complex.cos_neg, Complex.sin_neg]
  set φ : ℝ := Real.pi * (k : ℝ) / (N : ℝ)
  rw [show (-(Complex.sin (2 * (φ : ℂ))) * Complex.I) =
      -(Complex.sin (2 * (φ : ℂ)) * Complex.I) by ring]
  have hcancel :
      (2 : ℂ) - (Complex.cos (2 * (φ : ℂ)) + -(Complex.sin (2 * (φ : ℂ)) * Complex.I)) -
      (Complex.cos (2 * (φ : ℂ)) + Complex.sin (2 * (φ : ℂ)) * Complex.I) =
      ((2 - 2 * Real.cos (2 * φ) : ℝ) : ℂ) := by
    rw [show (2 : ℂ) * (φ : ℂ) = ((2 * φ : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos]
    push_cast; ring
  rw [hcancel]
  congr 1
  have htrig : 2 - 2 * Real.cos (2 * φ) = 4 * Real.sin φ ^ 2 := by
    rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq φ]
  rw [htrig]; unfold lapEig
  have hsq : Real.sin φ ^ 2 = Real.sin (Real.pi * (k.natAbs : ℝ) / (N : ℝ)) ^ 2 := by
    dsimp only [φ]
    rcases Int.natAbs_eq k with hk | hk
    · have hk_r : (k : ℝ) = (k.natAbs : ℝ) := by
        calc (k : ℝ) = ((k.natAbs : ℤ) : ℝ) := by exact congrArg Int.cast hk
          _ = (k.natAbs : ℝ) := Int.cast_natCast _
      rw [hk_r]
    · have hk_r : (k : ℝ) = -(k.natAbs : ℝ) := by
        calc (k : ℝ) = ((-(k.natAbs : ℤ)) : ℝ) := by exact congrArg Int.cast hk
          _ = -(k.natAbs : ℝ) := by rw [Int.cast_neg, Int.cast_natCast]
      rw [hk_r, show Real.pi * -(k.natAbs : ℝ) / (N : ℝ) = -(Real.pi * (k.natAbs : ℝ) / (N : ℝ)) by ring,
        Real.sin_neg, neg_sq]
  rw [hsq]

/-- **M32 Theorem 3b (Sharp Two-Sided Jordan Bound for `lapEig N k`)**:
For ALL `N ≥ 2` and `1 ≤ k ≤ N / 2`,
`16 k² / N² ≤ lapEig N k ≤ 4 π² k² / N²`. -/
theorem discrete_laplacian_two_sided_bound {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ N) :
    16 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ lapEig N k ∧
    lapEig N k ≤ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set θ : ℝ := Real.pi * (k : ℝ) / (N : ℝ)
  have hθ_nn : 0 ≤ θ := by positivity
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp only [θ]
    rw [div_le_div_iff₀ hNpos (by norm_num)]
    have hkN : (2 : ℝ) * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk2
    nlinarith [Real.pi_pos]
  have hlo : (2 / Real.pi) * θ ≤ Real.sin θ := Real.mul_le_sin hθ_nn hθ_le
  have hhi : Real.sin θ ≤ θ := Real.sin_le hθ_nn
  have hlo_eq : (2 / Real.pi) * θ = 2 * (k : ℝ) / (N : ℝ) := by
    dsimp only [θ]; field_simp [Real.pi_pos.ne', hNpos.ne']
  unfold lapEig
  constructor
  · have hsq : ((2 / Real.pi) * θ) ^ 2 ≤ Real.sin θ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlo 2
    rw [hlo_eq] at hsq
    calc 16 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 = 4 * (2 * (k : ℝ) / (N : ℝ)) ^ 2 := by ring
      _ ≤ 4 * Real.sin θ ^ 2 := by linarith
  · have hsq : Real.sin θ ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn (by linarith [Real.pi_pos])) hhi 2
    calc 4 * Real.sin θ ^ 2 ≤ 4 * θ ^ 2 := by linarith
      _ = 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2 := by dsimp only [θ]; ring

/-- **M32 Theorem 3c (Sobolev Energy Tail Decay)**:
If a signal satisfies the discrete Sobolev-`s` norm bound `∑_{k=1}^M (N² lapEig N k)^s cSq k ≤ B²`
(`s > 0`, `2 M ≤ N`), then its high-frequency tail energy decays at exact rate
`∑_{k ∈ [K, M]} cSq k ≤ B² / (16 K²)^s`! -/
theorem sobolev_energy_tail_bound {N K M : ℕ} {s B : ℝ} {cSq : ℕ → ℝ}
    (hN : 2 ≤ N) (hM : 2 * M ≤ N) (hK : 1 ≤ K) (hs : 0 < s)
    (hc_nn : ∀ k ∈ Finset.Icc 1 M, 0 ≤ cSq k)
    (hsob : ∑ k ∈ Finset.Icc 1 M, ((N : ℝ) ^ 2 * lapEig N k) ^ s * cSq k ≤ B ^ 2) :
    ∑ k ∈ Finset.Icc K M, cSq k ≤ B ^ 2 * ((16 : ℝ) ^ (-s)) * (K : ℝ) ^ (-2 * s) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : 0 < (16 * (K : ℝ) ^ 2) ^ s := Real.rpow_pos_of_pos (by positivity) s
  have hstep : (16 * (K : ℝ) ^ 2) ^ s * ∑ k ∈ Finset.Icc K M, cSq k ≤ B ^ 2 := by
    calc (16 * (K : ℝ) ^ 2) ^ s * ∑ k ∈ Finset.Icc K M, cSq k
        = ∑ k ∈ Finset.Icc K M, (16 * (K : ℝ) ^ 2) ^ s * cSq k := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.Icc K M, ((N : ℝ) ^ 2 * lapEig N k) ^ s * cSq k := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := le_trans hK (Finset.mem_Icc.mp hk).1
          have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
          have hlb := (discrete_laplacian_two_sided_bound hN hk1 (by omega)).1
          have hscaled : 16 * (K : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * lapEig N k := by
            have hkK : (K : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1) 2
            have : (N : ℝ) ^ 2 * (16 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2) = 16 * (k : ℝ) ^ 2 := by
              field_simp [hNpos.ne']
            nlinarith
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) hscaled hs.le)
            (hc_nn k (Finset.mem_Icc.mpr ⟨hk1, hkM⟩))
      _ ≤ ∑ k ∈ Finset.Icc 1 M, ((N : ℝ) ^ 2 * lapEig N k) ^ s * cSq k :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_Icc.mpr ⟨le_trans hK (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩)
            (fun k hk _ => mul_nonneg (Real.rpow_nonneg (by unfold lapEig; positivity) s) (hc_nn k hk))
      _ ≤ B ^ 2 := hsob
  have hinv_eq : ((16 * (K : ℝ) ^ 2) ^ s)⁻¹ = (16 : ℝ) ^ (-s) * (K : ℝ) ^ (-2 * s) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), mul_inv,
      ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by positivity),
      ← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg K)]
    congr 2; push_cast; ring
  calc ∑ k ∈ Finset.Icc K M, cSq k
      = ((16 * (K : ℝ) ^ 2) ^ s)⁻¹ * ((16 * (K : ℝ) ^ 2) ^ s * ∑ k ∈ Finset.Icc K M, cSq k) := by
        field_simp [hfac_pos.ne']
    _ ≤ ((16 * (K : ℝ) ^ 2) ^ s)⁻¹ * B ^ 2 := mul_le_mul_of_nonneg_left hstep (inv_pos.mpr hfac_pos).le
    _ = B ^ 2 * (16 : ℝ) ^ (-s) * (K : ℝ) ^ (-2 * s) := by rw [hinv_eq]; ring

/-- **M32 Theorem 3d (Emergent Matérn/Sobolev Scaling Law `Θ(t^{-(2s - 1)/(2α)})`)**:
For Matérn-like inverse-Laplacian covariance `lam k = (N² lapEig N k)^{-α}` (`α > 0`) and
Sobolev-`s` spectrum `cSq k = (N² lapEig N k)^{-s}` (`s > 1/2`), directly yields `M04`'s
scaling law with exact emergent exponent **`γ = (2s - 1) / (2α)`**! -/
theorem sobolev_matern_emergent_scaling {N M : ℕ} {α s : ℝ}
    (hN : 2 ≤ N) (hM : 2 * M ≤ N) (hα : 0 < α) (hs : 1 / 2 < s) :
    let lam : ℕ → ℝ := fun k => ((N : ℝ) ^ 2 * lapEig N k) ^ (-α)
    let cSq : ℕ → ℝ := fun k => ((N : ℝ) ^ 2 * lapEig N k) ^ (-s)
    let a : ℝ := 2 * α
    let b : ℝ := 2 * s
    let γ : ℝ := (2 * s - 1) / (2 * α)
    let κ_lo : ℝ := (4 * Real.pi ^ 2) ^ (-α)
    let κ_hi : ℝ := (16 : ℝ) ^ (-α)
    let μ_lo : ℝ := (4 * Real.pi ^ 2) ^ (-s)
    let μ_hi : ℝ := (16 : ℝ) ^ (-s)
    let p : ℕ := Nat.ceil (b / a)
    let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
        (1 + 1 / (b - 1))
    (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_lo * t →
      generalSpectralLoss lam cSq M t ≤ μ_hi * c_hi * (κ_lo * t) ^ (-γ)) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_hi * t → 2 * Nat.ceil ((κ_hi * t) ^ (1 / a)) ≤ M →
      μ_lo * c_lo * (κ_hi * t) ^ (-γ) ≤ generalSpectralLoss lam cSq M t) := by
  intro lam cSq a b γ κ_lo κ_hi μ_lo μ_hi p c_lo c_hi
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_env : ∀ k ∈ Finset.Icc 1 M, ∀ r : ℝ, 0 < r →
      (4 * Real.pi ^ 2) ^ (-r) * (k : ℝ) ^ (-(2 * r)) ≤ ((N : ℝ) ^ 2 * lapEig N k) ^ (-r) ∧
      ((N : ℝ) ^ 2 * lapEig N k) ^ (-r) ≤ (16 : ℝ) ^ (-r) * (k : ℝ) ^ (-(2 * r)) := by
    intro k hk r hr
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
    have hbd := discrete_laplacian_two_sided_bound hN hk1 (by omega)
    have hlo : 16 * (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * lapEig N k := by
      have : (N : ℝ) ^ 2 * (16 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2) = 16 * (k : ℝ) ^ 2 := by
        field_simp [hNpos.ne']
      nlinarith [hbd.1]
    have hhi : (N : ℝ) ^ 2 * lapEig N k ≤ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by
      have : (N : ℝ) ^ 2 * (4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2) =
          4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by field_simp [hNpos.ne']
      nlinarith [hbd.2]
    have hk_eq : ((k : ℝ) ^ 2) ^ (-r) = (k : ℝ) ^ (-(2 * r)) := by
      rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg k)]
      congr 1; push_cast; ring
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hNl_pos : 0 < (N : ℝ) ^ 2 * lapEig N k := by nlinarith [hlo, sq_pos_of_pos hkpos]
    constructor
    · calc (4 * Real.pi ^ 2) ^ (-r) * (k : ℝ) ^ (-(2 * r))
          = (4 * Real.pi ^ 2) ^ (-r) * ((k : ℝ) ^ 2) ^ (-r) := by rw [hk_eq]
        _ = (4 * Real.pi ^ 2 * (k : ℝ) ^ 2) ^ (-r) :=
            (Real.mul_rpow (by positivity) (by positivity)).symm
        _ ≤ ((N : ℝ) ^ 2 * lapEig N k) ^ (-r) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg hNl_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hNl_pos r)
              (Real.rpow_le_rpow hNl_pos.le hhi hr.le)
    · calc ((N : ℝ) ^ 2 * lapEig N k) ^ (-r)
          ≤ (16 * (k : ℝ) ^ 2) ^ (-r) := by
            rw [Real.rpow_neg hNl_pos.le, Real.rpow_neg (by positivity)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) r)
              (Real.rpow_le_rpow (by positivity) hlo hr.le)
        _ = (16 : ℝ) ^ (-r) * ((k : ℝ) ^ 2) ^ (-r) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (16 : ℝ) ^ (-r) * (k : ℝ) ^ (-(2 * r)) := by rw [hk_eq]
  have htr := spectral_transfer_to_m04 (a := a) (b := b)
    (κ_lo := κ_lo) (κ_hi := κ_hi) (μ_lo := μ_lo) (μ_hi := μ_hi)
    (lam := lam) (cSq := cSq) (M := M)
    (by dsimp only [a]; linarith) (by dsimp only [b]; linarith)
    (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by norm_num) _)
    (fun k hk => (hpow_env k hk α hα).1) (fun k hk => (hpow_env k hk α hα).2)
    (fun k hk => (hpow_env k hk s (by linarith)).1) (fun k hk => (hpow_env k hk s (by linarith)).2)
  exact htr

/-! ### 4. Sharp 3-Way Phase Separation (Failure & Separation Witnesses) -/

/-- **M32 Theorem 4a (Analytic Kernel + Rough Target → Logarithmic Plateau Failure)**:
When covariance decays exponentially (`lam k = e^{-α k}`, `α > 0`) while target energy decays as
a power law (`cSq k = k^{-b}`, `b > 1`), training stalls on a **logarithmic plateau**
`Ω((log t / α + 1)^{-(b - 1)})`! -/
theorem exp_kernel_rough_target_log_plateau {α b t : ℝ} {M : ℕ}
    (hα : 0 < α) (hb : 1 < b) (ht : 1 ≤ t)
    (hM : 2 * max 1 (Nat.ceil (Real.log t / α)) ≤ M) :
    (2 : ℝ) ^ (-b) * Real.exp (-2) * (Real.log t / α + 1) ^ (-(b - 1)) ≤
      generalSpectralLoss (fun k => Real.exp (-α * (k : ℝ))) (fun k => (k : ℝ) ^ (-b)) M t := by
  set k₀ : ℕ := max 1 (Nat.ceil (Real.log t / α))
  have hk₀_pos : 1 ≤ k₀ := le_max_left 1 _
  have hk₀_rpos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀_pos
  have hk₀_ge : Real.log t / α ≤ (k₀ : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
  have hk₀_le : (k₀ : ℝ) ≤ Real.log t / α + 1 := by
    have hlog_nn : 0 ≤ Real.log t / α := div_nonneg (Real.log_nonneg ht) hα.le
    dsimp only [k₀]
    rw [Nat.cast_max, max_le_iff]
    exact ⟨by linarith, (Nat.ceil_lt_add_one hlog_nn).le⟩
  have hsub : Finset.Icc k₀ (2 * k₀) ⊆ Finset.Icc 1 M := fun k hk =>
    Finset.mem_Icc.mpr ⟨le_trans hk₀_pos (Finset.mem_Icc.mp hk).1, le_trans (Finset.mem_Icc.mp hk).2 hM⟩
  have hcard : k₀ ≤ (Finset.Icc k₀ (2 * k₀)).card := by
    rw [Nat.card_Icc]; omega
  calc (2 : ℝ) ^ (-b) * Real.exp (-2) * (Real.log t / α + 1) ^ (-(b - 1))
      ≤ (2 : ℝ) ^ (-b) * Real.exp (-2) * (k₀ : ℝ) ^ (-(b - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hlog_nn : 0 ≤ Real.log t / α + 1 := by linarith [div_nonneg (Real.log_nonneg ht) hα.le]
        rw [Real.rpow_neg hlog_nn, Real.rpow_neg hk₀_rpos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hk₀_rpos (b - 1))
          (Real.rpow_le_rpow hk₀_rpos.le hk₀_le (by linarith))
    _ = (k₀ : ℝ) * (((2 * k₀ : ℕ) : ℝ) ^ (-b) * Real.exp (-2)) := by
        push_cast
        rw [Real.mul_rpow (by norm_num) hk₀_rpos.le]
        have hcomb : (k₀ : ℝ) * (k₀ : ℝ) ^ (-b) = (k₀ : ℝ) ^ (-(b - 1)) := by
          rw [show (k₀ : ℝ) * (k₀ : ℝ) ^ (-b) = (k₀ : ℝ) ^ (1 : ℝ) * (k₀ : ℝ) ^ (-b) by
            rw [Real.rpow_one], ← Real.rpow_add hk₀_rpos]
          congr 1; ring
        rw [← hcomb]; ring
    _ ≤ ((Finset.Icc k₀ (2 * k₀)).card : ℝ) * (((2 * k₀ : ℕ) : ℝ) ^ (-b) * Real.exp (-2)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ = ∑ _k ∈ Finset.Icc k₀ (2 * k₀), (((2 * k₀ : ℕ) : ℝ) ^ (-b) * Real.exp (-2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.Icc k₀ (2 * k₀), (k : ℝ) ^ (-b) * Real.exp (-2 * Real.exp (-α * (k : ℝ)) * t) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_lo : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1
        have hk_hi : (k : ℝ) ≤ ((2 * k₀ : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
        have hck : ((2 * k₀ : ℕ) : ℝ) ^ (-b) ≤ (k : ℝ) ^ (-b) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) b)
            (Real.rpow_le_rpow (by linarith) hk_hi (by linarith))
        have hαk : Real.log t ≤ α * (k : ℝ) := by
          have := mul_le_mul_of_nonneg_left (le_trans hk₀_ge hk_lo) hα.le
          rwa [mul_div_cancel₀ _ hα.ne'] at this
        have hprod : Real.exp (-α * (k : ℝ)) * t ≤ 1 := by
          calc Real.exp (-α * (k : ℝ)) * t
              ≤ Real.exp (-Real.log t) * t :=
                mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by linarith)
            _ = t⁻¹ * t := by rw [Real.exp_neg, Real.exp_log (by linarith)]
            _ = 1 := inv_mul_cancel₀ (by linarith)
        have hexp : Real.exp (-2) ≤ Real.exp (-2 * Real.exp (-α * (k : ℝ)) * t) :=
          Real.exp_le_exp.mpr (by linarith)
        exact mul_le_mul hck hexp (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)
    _ ≤ generalSpectralLoss (fun k => Real.exp (-α * (k : ℝ))) (fun k => (k : ℝ) ^ (-b)) M t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

/-- **M32 Theorem 4b (Logarithmic Plateau Eventually Strictly Exceeds Every Power Law)**:
For ALL `α, C₁, C₂, γ > 0` and `b > 1`, `C₂ t^{-γ} < C₁ (log t / α + 1)^{-(b - 1)}` eventually! -/
theorem log_plateau_beats_every_powerlaw {α b γ C₁ C₂ : ℝ}
    (hα : 0 < α) (hb : 1 < b) (hγ : 0 < γ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∀ᶠ t : ℝ in atTop, C₂ * t ^ (-γ) < C₁ * (Real.log t / α + 1) ^ (-(b - 1)) := by
  have hb1 : 0 < b - 1 := by linarith
  have hε : 0 < γ / (b - 1) := div_pos hγ hb1
  have hlo : Tendsto (fun t : ℝ => Real.log t / t ^ (γ / (b - 1))) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  have hlim : Tendsto (fun t : ℝ => (Real.log t / α + 1) / t ^ (γ / (b - 1))) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => (Real.log t / t ^ (γ / (b - 1))) / α) atTop (nhds 0) := by
      simpa [zero_div] using hlo.div_const α
    have h2 : Tendsto (fun t : ℝ => (t : ℝ) ^ (-(γ / (b - 1)))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hε
    have hsum : Tendsto (fun t : ℝ => (Real.log t / t ^ (γ / (b - 1))) / α + t ^ (-(γ / (b - 1))))
        atTop (nhds 0) := by simpa only [add_zero] using h1.add h2
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    rw [Real.rpow_neg (by linarith : 0 ≤ t)]
    field_simp [hα.ne', (Real.rpow_pos_of_pos (by linarith : 0 < t) (γ / (b - 1))).ne']
  have hδ : 0 < (C₁ / C₂) ^ (1 / (b - 1)) := Real.rpow_pos_of_pos (div_pos hC₁ hC₂) _
  filter_upwards [hlim.eventually (gt_mem_nhds hδ), eventually_ge_atTop (1 : ℝ)] with t ht ht1
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hnum_pos : 0 < Real.log t / α + 1 := by linarith [div_nonneg (Real.log_nonneg ht1) hα.le]
  have hpow : ((Real.log t / α + 1) / t ^ (γ / (b - 1))) ^ (b - 1) < C₁ / C₂ := by
    calc ((Real.log t / α + 1) / t ^ (γ / (b - 1))) ^ (b - 1)
        < ((C₁ / C₂) ^ (1 / (b - 1))) ^ (b - 1) :=
          Real.rpow_lt_rpow (by positivity) ht hb1
      _ = C₁ / C₂ := by
          rw [← Real.rpow_mul (div_pos hC₁ hC₂).le, one_div_mul_cancel hb1.ne', Real.rpow_one]
  rw [Real.div_rpow hnum_pos.le (Real.rpow_nonneg ht_pos.le _),
      ← Real.rpow_mul ht_pos.le, div_mul_cancel₀ γ hb1.ne'] at hpow
  have hmul : (Real.log t / α + 1) ^ (b - 1) < (C₁ / C₂) * t ^ γ :=
    (div_lt_iff₀ (Real.rpow_pos_of_pos ht_pos γ)).mp hpow
  rw [Real.rpow_neg ht_pos.le, Real.rpow_neg hnum_pos.le]
  have h1 : C₂ * (Real.log t / α + 1) ^ (b - 1) < C₁ * t ^ γ := by
    have := mul_lt_mul_of_pos_left hmul hC₂
    rwa [← mul_assoc, mul_div_cancel₀ _ hC₂.ne'] at this
  have hx_ne : (Real.log t / α + 1) ^ (b - 1) ≠ 0 := (Real.rpow_pos_of_pos hnum_pos (b - 1)).ne'
  have htg_ne : t ^ γ ≠ 0 := (Real.rpow_pos_of_pos ht_pos γ).ne'
  calc C₂ * (t ^ γ)⁻¹ = (C₂ * (Real.log t / α + 1) ^ (b - 1)) *
        ((t ^ γ)⁻¹ * ((Real.log t / α + 1) ^ (b - 1))⁻¹) := by
        rw [show (C₂ * (Real.log t / α + 1) ^ (b - 1)) *
            ((t ^ γ)⁻¹ * ((Real.log t / α + 1) ^ (b - 1))⁻¹) =
            C₂ * (t ^ γ)⁻¹ * ((Real.log t / α + 1) ^ (b - 1) * ((Real.log t / α + 1) ^ (b - 1))⁻¹) by ring,
          mul_inv_cancel₀ hx_ne, mul_one]
    _ < (C₁ * t ^ γ) * ((t ^ γ)⁻¹ * ((Real.log t / α + 1) ^ (b - 1))⁻¹) :=
        mul_lt_mul_of_pos_right h1
          (mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos ht_pos γ))
            (inv_pos.mpr (Real.rpow_pos_of_pos hnum_pos (b - 1))))
    _ = C₁ * ((Real.log t / α + 1) ^ (b - 1))⁻¹ := by
        rw [show (C₁ * t ^ γ) * ((t ^ γ)⁻¹ * ((Real.log t / α + 1) ^ (b - 1))⁻¹) =
            C₁ * ((Real.log t / α + 1) ^ (b - 1))⁻¹ * (t ^ γ * (t ^ γ)⁻¹) by ring,
          mul_inv_cancel₀ htg_ne, mul_one]

/-- **M32 Theorem 4c (Power-Law Kernel + Analytic Target → Stretched-Exponential Decay)**:
When covariance is power-law (`lam k = k^{-a}`, `a > 0`) while target energy is analytic
(`cSq k = e^{-β k}`, `β > 0`), loss decays **stretched-exponentially**
`O(exp(-min(2, β) t^{1/(a+1)}))` for ALL `t ≥ 1` and ALL `M : ℕ`! -/
theorem powerlaw_kernel_analytic_target_stretched_exp {a β t : ℝ} {M : ℕ}
    (ha : 0 < a) (hβ : 0 < β) (ht : 1 ≤ t) :
    generalSpectralLoss (fun k => (k : ℝ) ^ (-a)) (fun k => Real.exp (-β * (k : ℝ))) M t ≤
      (2 / (1 - Real.exp (-β))) * Real.exp (-min 2 β * t ^ (1 / (a + 1))) := by
  have hq_pos : 0 < Real.exp (-β) := Real.exp_pos _
  have hq_lt1 : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hdenom : 0 < 1 - Real.exp (-β) := by linarith
  have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, (Real.exp (-β)) ^ j ≤ 1 / (1 - Real.exp (-β)) := fun n => by
    have h := geom_sum_mul (Real.exp (-β)) n
    rw [le_div_iff₀ hdenom]
    linarith [pow_nonneg hq_pos.le n]
  set u : ℝ := t ^ (1 / (a + 1))
  have hu_ge1 : 1 ≤ u := Real.one_le_rpow ht (div_pos zero_lt_one (by linarith)).le
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
  set K : ℕ := Nat.floor u
  have hK_le : (K : ℝ) ≤ u := Nat.floor_le hu_pos.le
  have hu_lt : u ≤ ((K + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one u).le
  have hsplit : generalSpectralLoss (fun k => (k : ℝ) ^ (-a))
        (fun k => Real.exp (-β * (k : ℝ))) M t =
      (∑ k ∈ (Finset.Icc 1 M).filter (· ≤ K),
        Real.exp (-β * (k : ℝ)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t)) +
      (∑ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k ≤ K),
        Real.exp (-β * (k : ℝ)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hhead : ∑ k ∈ (Finset.Icc 1 M).filter (· ≤ K),
        Real.exp (-β * (k : ℝ)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t) ≤
      (1 / (1 - Real.exp (-β))) * Real.exp (-2 * u) := by
    have hu_pow : u ^ (-a) * t = u := by
      dsimp only [u]
      rw [← Real.rpow_mul (by linarith : 0 ≤ t),
        show t ^ (1 / (a + 1) * -a) * t = t ^ (1 / (a + 1) * -a) * t ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add (by linarith : 0 < t)]
      congr 1; field_simp [(by linarith : a + 1 ≠ 0)]; ring
    calc ∑ k ∈ (Finset.Icc 1 M).filter (· ≤ K),
          Real.exp (-β * (k : ℝ)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t)
        ≤ ∑ k ∈ (Finset.Icc 1 M).filter (· ≤ K),
            Real.exp (-β * (k : ℝ)) * Real.exp (-2 * u) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
          have hk_le : (k : ℝ) ≤ u := le_trans (Nat.cast_le.mpr (Finset.mem_filter.mp hk).2) hK_le
          have hka : u ^ (-a) ≤ (k : ℝ) ^ (-a) := by
            rw [Real.rpow_neg hu_pos.le, Real.rpow_neg (by linarith)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) a)
              (Real.rpow_le_rpow (by linarith) hk_le ha.le)
          have hmul_u : u ≤ (k : ℝ) ^ (-a) * t := by
            calc u = u ^ (-a) * t := hu_pow.symm
              _ ≤ (k : ℝ) ^ (-a) * t := mul_le_mul_of_nonneg_right hka (by linarith only [ht])
          have hexp : Real.exp (-2 * (k : ℝ) ^ (-a) * t) ≤ Real.exp (-2 * u) :=
            Real.exp_le_exp.mpr (by linarith only [hmul_u])
          exact mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ = (∑ k ∈ (Finset.Icc 1 M).filter (· ≤ K), Real.exp (-β * (k : ℝ))) * Real.exp (-2 * u) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ k ∈ Finset.range (M + 1), (Real.exp (-β)) ^ k) * Real.exp (-2 * u) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hsub : (Finset.Icc 1 M).filter (· ≤ K) ⊆ Finset.range (M + 1) := fun k hk =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2)
          calc ∑ k ∈ (Finset.Icc 1 M).filter (· ≤ K), Real.exp (-β * (k : ℝ))
              = ∑ k ∈ (Finset.Icc 1 M).filter (· ≤ K), (Real.exp (-β)) ^ k :=
                Finset.sum_congr rfl fun k _ => by rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ ∑ k ∈ Finset.range (M + 1), (Real.exp (-β)) ^ k :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq_pos.le _
      _ ≤ (1 / (1 - Real.exp (-β))) * Real.exp (-2 * u) :=
          mul_le_mul_of_nonneg_right (hgeom (M + 1)) (Real.exp_pos _).le
  have htail : ∑ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k ≤ K),
        Real.exp (-β * (k : ℝ)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t) ≤
      (1 / (1 - Real.exp (-β))) * Real.exp (-β * u) := by
    calc ∑ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k ≤ K),
          Real.exp (-β * (k : ℝ)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t)
        ≤ ∑ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k ≤ K), Real.exp (-β * (k : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hle1 : Real.exp (-2 * (k : ℝ) ^ (-a) * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have : 0 ≤ (k : ℝ) ^ (-a) * t := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (by linarith)
              linarith)
          nlinarith only [hle1, Real.exp_pos (-β * (k : ℝ))]
      _ ≤ ∑ j ∈ Finset.range (M + 1), Real.exp (-β * u) * (Real.exp (-β)) ^ j := by
          have hinj : ∀ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k ≤ K),
              Real.exp (-β * (k : ℝ)) ≤ Real.exp (-β * u) * (Real.exp (-β)) ^ (k - (K + 1)) := by
            intro k hk
            have hk_ge : K + 1 ≤ k := by have := (Finset.mem_filter.mp hk).2; omega
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hk_eq : (k : ℝ) = ((K + 1 : ℕ) : ℝ) + ((k - (K + 1) : ℕ) : ℝ) := by
              exact_mod_cast (by omega : k = (K + 1) + (k - (K + 1)))
            rw [hk_eq]; nlinarith only [hβ, hu_lt]
          have hreind : ∑ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k ≤ K),
                Real.exp (-β * u) * (Real.exp (-β)) ^ (k - (K + 1)) ≤
              ∑ j ∈ Finset.range (M + 1), Real.exp (-β * u) * (Real.exp (-β)) ^ j := by
            rw [← Finset.sum_image (f := fun j => Real.exp (-β * u) * (Real.exp (-β)) ^ j)
              (g := fun k => k - (K + 1)) (by
                intro k₁ h₁ k₂ h₂ he
                have g₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
                have g₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
                dsimp only at he
                omega)]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => mul_nonneg (Real.exp_pos _).le (pow_nonneg hq_pos.le _)
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
            have hkM := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
            exact Finset.mem_range.mpr (by omega)
          exact (Finset.sum_le_sum hinj).trans hreind
      _ = Real.exp (-β * u) * ∑ j ∈ Finset.range (M + 1), (Real.exp (-β)) ^ j :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-β * u) * (1 / (1 - Real.exp (-β))) :=
          mul_le_mul_of_nonneg_left (hgeom (M + 1)) (Real.exp_pos _).le
      _ = (1 / (1 - Real.exp (-β))) * Real.exp (-β * u) := mul_comm _ _
  have he1 : Real.exp (-2 * u) ≤ Real.exp (-min 2 β * u) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left 2 β])
  have he2 : Real.exp (-β * u) ≤ Real.exp (-min 2 β * u) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right 2 β])
  rw [hsplit]
  have hfac_nn : 0 ≤ 1 / (1 - Real.exp (-β)) := by positivity
  calc (∑ k ∈ (Finset.Icc 1 M).filter (· ≤ K),
          Real.exp (-β * (k : ℝ)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t)) +
        (∑ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k ≤ K),
          Real.exp (-β * (k : ℝ)) * Real.exp (-2 * (k : ℝ) ^ (-a) * t))
      ≤ (1 / (1 - Real.exp (-β))) * Real.exp (-2 * u) +
        (1 / (1 - Real.exp (-β))) * Real.exp (-β * u) := add_le_add hhead htail
    _ ≤ (1 / (1 - Real.exp (-β))) * Real.exp (-min 2 β * u) +
        (1 / (1 - Real.exp (-β))) * Real.exp (-min 2 β * u) :=
        add_le_add (mul_le_mul_of_nonneg_left he1 hfac_nn) (mul_le_mul_of_nonneg_left he2 hfac_nn)
    _ = (2 / (1 - Real.exp (-β))) * Real.exp (-min 2 β * u) := by ring

/-! ### 5. Separating True Compute Scaling from Systems Overhead -/

/-- **M32 Theorem 5a (Fixed Systems Overhead: Apparent Plateau & Asymptotic Recovery)**:
For total compute `C = cStep * t + cFixed` (`cStep, cFixed > 0`) and true loss scaling
`c_lo t^{-γ} ≤ L(t) ≤ c_hi t^{-γ}` (`γ > 0`):
1. For `t ≤ cFixed / cStep`, `C ∈ [cFixed, 2 cFixed]` and `L(t) ≥ c_lo (cFixed / cStep)^{-γ}`;
2. For `t ≥ cFixed / cStep`, `cStep * t ≤ C ≤ 2 cStep * t` and true exponent `γ` is recovered:
   `c_lo cStep^γ C^{-γ} ≤ L(t) ≤ c_hi (2 cStep)^γ C^{-γ}`! -/
theorem fixed_overhead_apparent_plateau_and_recovery {cStep cFixed γ c_lo c_hi t L : ℝ}
    (hcs : 0 < cStep) (hcf : 0 < cFixed) (hγ : 0 < γ) (hlo : 0 < c_lo) (hhi : 0 < c_hi)
    (ht : 0 < t) (hL_lo : c_lo * t ^ (-γ) ≤ L) (hL_hi : L ≤ c_hi * t ^ (-γ)) :
    let C := cStep * t + cFixed
    (t ≤ cFixed / cStep → cFixed ≤ C ∧ C ≤ 2 * cFixed ∧ c_lo * (cFixed / cStep) ^ (-γ) ≤ L) ∧
    (cFixed / cStep ≤ t →
      cStep * t ≤ C ∧ C ≤ 2 * cStep * t ∧
      c_lo * cStep ^ γ * C ^ (-γ) ≤ L ∧ L ≤ c_hi * (2 * cStep) ^ γ * C ^ (-γ)) := by
  intro C
  constructor
  · intro hle
    have hmul : cStep * t ≤ cFixed := by rwa [le_div_iff₀' hcs] at hle
    refine ⟨by dsimp only [C]; linarith [mul_nonneg hcs.le ht.le], by dsimp only [C]; linarith, ?_⟩
    calc c_lo * (cFixed / cStep) ^ (-γ)
        ≤ c_lo * t ^ (-γ) := by
          refine mul_le_mul_of_nonneg_left ?_ hlo.le
          rw [Real.rpow_neg (by positivity), Real.rpow_neg ht.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos ht γ) (Real.rpow_le_rpow ht.le hle hγ.le)
      _ ≤ L := hL_lo
  · intro hge
    have hmul : cFixed ≤ cStep * t := by rwa [div_le_iff₀' hcs] at hge
    have hC_lo : cStep * t ≤ C := by dsimp only [C]; linarith
    have hC_hi : C ≤ 2 * cStep * t := by dsimp only [C]; linarith
    have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos hcs ht) hC_lo
    refine ⟨hC_lo, hC_hi, ?_, ?_⟩
    · have h1 : C ^ (-γ) ≤ (cStep * t) ^ (-γ) := by
        rw [Real.rpow_neg hC_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) γ)
          (Real.rpow_le_rpow (by positivity) hC_lo hγ.le)
      calc c_lo * cStep ^ γ * C ^ (-γ)
          ≤ c_lo * cStep ^ γ * (cStep * t) ^ (-γ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c_lo * t ^ (-γ) := by
            rw [Real.mul_rpow hcs.le ht.le, mul_assoc (c_lo), ← mul_assoc (cStep ^ γ),
              ← Real.rpow_add hcs, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ L := hL_lo
    · have h1 : (2 * cStep * t) ^ (-γ) ≤ C ^ (-γ) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hC_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hC_pos γ)
          (Real.rpow_le_rpow hC_pos.le hC_hi hγ.le)
      calc L ≤ c_hi * t ^ (-γ) := hL_hi
        _ = c_hi * (2 * cStep) ^ γ * (2 * cStep * t) ^ (-γ) := by
            rw [Real.mul_rpow (by positivity) ht.le, mul_assoc c_hi, ← mul_assoc ((2 * cStep) ^ γ),
              ← Real.rpow_add (by positivity : 0 < 2 * cStep), add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ c_hi * (2 * cStep) ^ γ * C ^ (-γ) := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **M32 Theorem 5b (Super-Linear Systems Overhead Strictly Degrades Apparent Exponent)**:
If total compute satisfies `cLo * t^β ≤ C ≤ cHi * t^β` with `β > 1` (e.g. quadratic attention or
communication blowup), a true loss scaling `L(t) ∈ [c_lo t^{-γ}, c_hi t^{-γ}]` appears in compute
space with **strictly degraded exponent `γ / β < γ`**! -/
theorem superlinear_overhead_degrades_exponent {cLo cHi β γ c_lo c_hi t C L : ℝ}
    (hcLo : 0 < cLo) (hcHi : 0 < cHi) (hβ : 1 < β) (hγ : 0 < γ)
    (hlo : 0 < c_lo) (hhi : 0 < c_hi) (ht : 0 < t)
    (hC_lo : cLo * t ^ β ≤ C) (hC_hi : C ≤ cHi * t ^ β)
    (hL_lo : c_lo * t ^ (-γ) ≤ L) (hL_hi : L ≤ c_hi * t ^ (-γ)) :
    γ / β < γ ∧
    c_lo * cLo ^ (γ / β) * C ^ (-(γ / β)) ≤ L ∧
    L ≤ c_hi * cHi ^ (γ / β) * C ^ (-(γ / β)) := by
  have hβ_pos : 0 < β := by linarith
  have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos hcLo (Real.rpow_pos_of_pos ht β)) hC_lo
  have hpow_id : ∀ c : ℝ, 0 < c → c ^ (γ / β) * (c * t ^ β) ^ (-(γ / β)) = t ^ (-γ) := fun c hc => by
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg ht.le β), ← mul_assoc, ← Real.rpow_add hc,
      add_neg_cancel, Real.rpow_zero, one_mul, ← Real.rpow_mul ht.le]
    congr 1; field_simp [hβ_pos.ne']
  refine ⟨div_lt_self hγ hβ, ?_, ?_⟩
  · have h1 : C ^ (-(γ / β)) ≤ (cLo * t ^ β) ^ (-(γ / β)) := by
      rw [Real.rpow_neg hC_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hC_lo (div_pos hγ hβ_pos).le)
    calc c_lo * cLo ^ (γ / β) * C ^ (-(γ / β))
        ≤ c_lo * cLo ^ (γ / β) * (cLo * t ^ β) ^ (-(γ / β)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = c_lo * (cLo ^ (γ / β) * (cLo * t ^ β) ^ (-(γ / β))) := by ring
      _ = c_lo * t ^ (-γ) := by rw [hpow_id cLo hcLo]
      _ ≤ L := hL_lo
  · have h1 : (cHi * t ^ β) ^ (-(γ / β)) ≤ C ^ (-(γ / β)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hC_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hC_pos _)
        (Real.rpow_le_rpow hC_pos.le hC_hi (div_pos hγ hβ_pos).le)
    calc L ≤ c_hi * t ^ (-γ) := hL_hi
      _ = c_hi * (cHi ^ (γ / β) * (cHi * t ^ β) ^ (-(γ / β))) := by rw [hpow_id cHi hcHi]
      _ = c_hi * cHi ^ (γ / β) * (cHi * t ^ β) ^ (-(γ / β)) := by ring
      _ ≤ c_hi * cHi ^ (γ / β) * C ^ (-(γ / β)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)

/-! ### 6. Concrete Quantitative Witness (`m32_spectral_emergence_witness`) -/

/-- **M32 Concrete Witness**:
1. Depth-`3` (`8 × 8`) hierarchical latent tree (`q = 1, s = 1/4`): exact Haar eigenvalues `7, 3, 1`,
   exact orthogonality (`d=0, m=0` vs `d=1, m=0`), exact norm² `8`, and emergent exponent **`γ = 1`**;
2. Discrete `N = 8` Laplacian: exact rational eigenvalues `lapEig 8 2 = 2` and `lapEig 8 4 = 4`
   inside the Jordan envelope `[16 k² / 64, 4 π² k² / 64]`;
3. 3-way separation (`α = 1, b = 2, a = 1, β = 1`): analytic-kernel/rough-target logarithmic plateau
   `≥ (1/4) e^{-2} (log t + 1)^{-1}` vs power-law/analytic-target `≤ (2/(1 - e^{-1})) e^{-√t}`;
4. Systems overhead (`γ = 1, β = 2`): quadratic overhead degrades true `C^{-1}` strictly to `C^{-1/2}`. -/
theorem m32_spectral_emergence_witness :
    (hierTreeEig 3 0 1 = 7 ∧ hierTreeEig 3 1 1 = 3 ∧ hierTreeEig 3 2 1 = 1 ∧
      (∑ i : Fin (2 ^ 3), haarVec 3 0 0 i * haarVec 3 0 0 i = 8) ∧
      (∑ i : Fin (2 ^ 3), haarVec 3 0 0 i * haarVec 3 1 0 i = 0) ∧
      Real.log (1 / (2 * (1 / 4 : ℝ))) / Real.log (2 / (1 : ℝ)) = 1) ∧
    (lapEig 8 2 = 2 ∧ lapEig 8 4 = 4 ∧
      16 * (2 : ℝ) ^ 2 / (8 : ℝ) ^ 2 ≤ lapEig 8 2 ∧
      lapEig 8 2 ≤ 4 * Real.pi ^ 2 * (2 : ℝ) ^ 2 / (8 : ℝ) ^ 2) ∧
    ((∀ t : ℝ, 1 ≤ t → ∀ M : ℕ, 2 * max 1 (Nat.ceil (Real.log t / 1)) ≤ M →
        (1 / 4 : ℝ) * Real.exp (-2) * (Real.log t + 1) ^ (-(1 : ℝ)) ≤
          generalSpectralLoss (fun k => Real.exp (-1 * (k : ℝ))) (fun k => (k : ℝ) ^ (-(2 : ℝ))) M t) ∧
      (∀ t : ℝ, 1 ≤ t → ∀ M : ℕ,
        generalSpectralLoss (fun k => (k : ℝ) ^ (-(1 : ℝ))) (fun k => Real.exp (-1 * (k : ℝ))) M t ≤
          (2 / (1 - Real.exp (-1))) * Real.exp (-t ^ (1 / 2 : ℝ)))) ∧
    ((1 : ℝ) / 2 < 1 ∧ ∀ t : ℝ, 0 < t →
      (1 : ℝ) * (1 : ℝ) ^ ((1 : ℝ) / 2) * (t ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 : ℝ))) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨by norm_num, ?_⟩⟩
  · unfold hierTreeEig
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]; norm_num
  · unfold hierTreeEig
    rw [show Finset.Icc 2 3 = {2, 3} by decide]; norm_num
  · unfold hierTreeEig
    rw [show Finset.Icc 3 3 = {3} by decide]; norm_num
  · have h := (haarVec_orthogonal (L := 3) (d₁ := 0) (m₁ := 0) (d₂ := 0) (m₂ := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    norm_num at h; exact h
  · have h := (haarVec_orthogonal (L := 3) (d₁ := 0) (m₁ := 0) (d₂ := 1) (m₂ := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    simpa using h
  · rw [show (1 / (2 * (1 / 4 : ℝ)) : ℝ) = 2 by norm_num, show (2 / (1 : ℝ) : ℝ) = 2 by norm_num]
    exact div_self (Real.log_pos (by norm_num)).ne'
  · unfold lapEig
    push_cast
    rw [show Real.pi * (2 : ℝ) / (8 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four]
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · unfold lapEig
    push_cast
    rw [show Real.pi * (4 : ℝ) / (8 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  · exact (discrete_laplacian_two_sided_bound (N := 8) (k := 2) (by norm_num) (by norm_num) (by norm_num)).1
  · exact (discrete_laplacian_two_sided_bound (N := 8) (k := 2) (by norm_num) (by norm_num) (by norm_num)).2
  · intro t ht M hM
    have h := exp_kernel_rough_target_log_plateau (α := 1) (b := 2) (t := t) (M := M)
      one_pos (by norm_num) ht hM
    have h2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    rw [h2, div_one, show (-(2 - 1 : ℝ)) = -(1 : ℝ) by ring] at h
    exact h
  · intro t ht M
    have h := powerlaw_kernel_analytic_target_stretched_exp (a := 1) (β := 1) (t := t) (M := M)
      one_pos one_pos ht
    have harg : -min (2 : ℝ) 1 * t ^ ((1 : ℝ) / (1 + 1)) = -t ^ (1 / 2 : ℝ) := by
      rw [show min (2 : ℝ) 1 = 1 by norm_num, neg_one_mul,
        show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num]
    rwa [harg] at h
  · intro t ht
    have h := (superlinear_overhead_degrades_exponent
      (cLo := 1) (cHi := 1) (β := 2) (γ := 1) (c_lo := 1) (c_hi := 1)
      (t := t) (C := t ^ (2 : ℝ)) (L := t ^ (-(1 : ℝ)))
      one_pos one_pos (by norm_num) one_pos one_pos one_pos ht
      (by simp) (by simp) (by simp) (by simp)).2.1
    norm_num at h ⊢; exact h

end TheoryLab.NNSubRiemannian.M32
