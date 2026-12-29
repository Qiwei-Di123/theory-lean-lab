import Mathlib

/-!
# A49 — Harmonic Analysis, Circulant/CNN Equivariance, Donoho–Stark Uncertainty, Aliasing & Haar/FNO (`A-14`)

Opens the brand-new Level-2 frontier **`A-14`: Harmonic Analysis, Convolution/FFT Geometry,
Sampling/Aliasing & Wavelet Multiresolution Neural Operators** (224th Lean file).

Every statement is proved over exact finite abelian groups `ZMod N` (complex DFT) and
finite real vectors `Fin (2 * M) → ℝ` / `Fin (2^L) → ℝ` (Haar multiresolution), with zero
`sorry`, zero `admit`, and zero custom axioms:

1. **Unitary DFT, Convolution Theorem, Circulant Spectrum & Exact CNN Equivariance
   (`dft_unitary_convolution_and_circulant_iff`)**:
   - Exact character algebra (`eChar N a = exp(2πi a.val / N)`), orthogonality, exact
     inversion (`idft ∘ dft = id`, `dft ∘ idft = id`), and exact Plancherel/Parseval identity.
   - Exact **Convolution Theorem** `dft N (circConv h x) k = dft N h k * dft N x k`.
   - Exact spectral operator-norm envelope & sharpness:
     `(∀ k, m ≤ ‖ĥ_k‖ ∧ ‖ĥ_k‖ ≤ M) ⇒ m² ‖x‖₂² ≤ ‖h ⋆ x‖₂² ≤ M² ‖x‖₂²`,
     with exact attainment on every Fourier eigenmode `eChar N (k₀ * ·)`.
   - Exact **Translation-Equivariance Characterization (`CNN iff Circulant`)**:
     a linear map `L : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ)` commutes with cyclic shift `shift1`
     **if and only if** `L = circConv h` for some kernel `h` (uniquely `h = L δ_0`,
     collapsing `N²` parameters to `N` and simultaneously diagonalizing `L` in the Fourier basis!).

2. **Donoho–Stark Discrete Uncertainty Principle & Exact Divisor-Comb Tightness
   (`donoho_stark_uncertainty_and_tightness`)**:
   - For every nonzero `x : ZMod N → ℂ`,
     `N ≤ |supp x| · |supp (dft N x)|` and AM-GM corollary `2 √N ≤ |supp x| + |supp (dft N x)|`.
   - Exact tightness on **every** divisor Dirac comb (`N = m * d`, `m, d ≥ 1`):
     `|supp comb| = m`, `|supp (dft N comb)| = d`, `|supp comb| · |supp (dft N comb)| = N`.

3. **Shannon–Nyquist Stride-`s` Aliasing Folding, Bandlimited Recovery, FNO Truncation &
   NeRF Shift-Invariant NTK (`nyquist_aliasing_folding_and_fno_truncation`)**:
   - Exact stride-`s` spectral folding (`N = s * M`):
     `dft M (sub x) q = (1/s) ∑_{j : Fin s} dft N x (q + j * M)`.
   - Unified exact zero-loss recovery for **any** band `B : Finset (ZMod N)` with at most one
     representative per residue class mod `M` (covering low-pass, symmetric Nyquist, and bandpass!).
   - Exact aliasing collision: for `s ≥ 2`, `eChar N q` and `eChar N (q + M)` are orthogonal on
     `ZMod N` (`‖u - v‖₂² = 2N`) yet pointwise identical after stride-`s` subsampling.
   - Exact **FNO mode-truncation projection** (`P² = P`, `P* = P`, Pythagorean energy split,
     exact `L²` residual `(1/N) ∑_{k ∉ K} ‖x̂_k‖²`).
   - Exact **NeRF Fourier-feature shift-invariant kernel** `⟪γ(x), γ(y)⟫ = ∑ cos(b_j (x - y))`.

4. **Haar Orthogonal Wavelet Multiresolution, U-Net Skip Separation & Witnesses
   (`haar_mra_orthogonal_unet_and_a49_witness`)**:
   - Exact 1-level Haar analysis/synthesis (`c_k, d_k = (x_{2k} ± x_{2k+1})/√2`):
     exact Parseval energy conservation, zero-error reconstruction, exact bottleneck-loss error
     `∑ d_k²` when skipping details are dropped (100% erasure of alternating modes `(-1)^n`).
   - Exact multi-level `L`-stage dyadic Haar pyramid (`Fin (2^L) → ℝ`) energy conservation.
   - Concrete witnesses: `N = 6` Dirac comb (`2 · 3 = 6`), `N = 4, s = 2` Nyquist collision,
     `N = 4` averaging filter `(1/2, 1/2, 0, 0)` checkerboard kill, and 2-level Haar `(1, -1, 3, 1)`.
-/

open scoped BigOperators
open Complex

namespace TheoryLab.NNSubRiemannian.A49

/-! ### 1. Finite-Group Characters, Unitary DFT, Convolution & CNN Equivariance -/

/-- Additive character `e_N(a) = exp(2πi · a.val / N)` on `ZMod N`. -/
noncomputable def eChar (N : ℕ) (a : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (N : ℂ))

lemma eChar_zero (N : ℕ) : eChar N 0 = 1 := by
  simp [eChar]

lemma eChar_ne_zero (N : ℕ) (a : ZMod N) : eChar N a ≠ 0 :=
  Complex.exp_ne_zero _

lemma eChar_natCast (N : ℕ) [NeZero N] (m : ℕ) :
    eChar N (m : ZMod N) = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) := by
  unfold eChar
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdiv : m = N * (m / N) + m % N := (Nat.div_add_mod m N).symm
  rw [ZMod.val_natCast]
  have hsplit : 2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ) =
      2 * Real.pi * Complex.I * ((m % N : ℕ) : ℂ) / (N : ℂ) +
      ((m / N : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hmc : (m : ℂ) = (N : ℂ) * ((m / N : ℕ) : ℂ) + ((m % N : ℕ) : ℂ) := by
      exact_mod_cast hdiv
    rw [hmc]
    field_simp [hN]
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma eChar_add (N : ℕ) [NeZero N] (a b : ZMod N) :
    eChar N (a + b) = eChar N a * eChar N b := by
  have ha : ((a.val : ℕ) : ZMod N) = a := ZMod.natCast_zmod_val a
  have hb : ((b.val : ℕ) : ZMod N) = b := ZMod.natCast_zmod_val b
  have hab : (((a.val + b.val : ℕ) : ZMod N)) = a + b := by push_cast; rw [ha, hb]
  rw [← hab, eChar_natCast]
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eChar_neg (N : ℕ) [NeZero N] (a : ZMod N) :
    eChar N (-a) = starRingEnd ℂ (eChar N a) := by
  have h1 : eChar N a * eChar N (-a) = 1 := by
    rw [← eChar_add, add_neg_cancel, eChar_zero]
  have h2 : eChar N a * starRingEnd ℂ (eChar N a) = 1 := by
    unfold eChar
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have harg : 2 * ↑Real.pi * I * ↑a.val / ↑N +
        starRingEnd ℂ (2 * ↑Real.pi * I * ↑a.val / ↑N) = 0 := by
      have hc_nat : ∀ k : ℕ, starRingEnd ℂ (k : ℂ) = (k : ℂ) := fun k => map_natCast _ k
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, hc_nat]
      ring
    rw [harg, Complex.exp_zero]
  exact mul_left_cancel₀ (eChar_ne_zero N a) (h1.trans h2.symm)

lemma eChar_sub (N : ℕ) [NeZero N] (a b : ZMod N) :
    eChar N (a - b) = eChar N a * starRingEnd ℂ (eChar N b) := by
  rw [sub_eq_add_neg, eChar_add, eChar_neg]

lemma norm_eChar (N : ℕ) [NeZero N] (a : ZMod N) : ‖eChar N a‖ = 1 := by
  unfold eChar
  have h : 2 * (Real.pi : ℂ) * I * (a.val : ℂ) / (N : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eChar_mul_eq_one_iff (N : ℕ) [NeZero N] (a : ZMod N) :
    eChar N a = 1 ↔ a = 0 := by
  constructor
  · intro h
    unfold eChar at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hvalc : (a.val : ℂ) = (n : ℂ) * (N : ℂ) := by
      have : (2 * (Real.pi : ℂ) * I) * ((a.val : ℂ) / (N : ℂ)) =
          (2 * (Real.pi : ℂ) * I) * (n : ℂ) := by
        calc (2 * (Real.pi : ℂ) * I) * ((a.val : ℂ) / (N : ℂ))
            = 2 * (Real.pi : ℂ) * I * (a.val : ℂ) / (N : ℂ) := by ring
          _ = (n : ℂ) * (2 * (Real.pi : ℂ) * I) := hn
          _ = (2 * (Real.pi : ℂ) * I) * (n : ℂ) := by ring
      have hdiv := mul_left_cancel₀ h2piI this
      exact (div_eq_iff hNc).mp hdiv
    have hvalr : (a.val : ℝ) = (n : ℝ) * (N : ℝ) := by exact_mod_cast hvalc
    have hlt : (a.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr a.val_lt
    have hnn : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg a.val
    have hn_lt : n < 1 := by
      by_contra hge; push_neg at hge
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
      nlinarith
    have hn_gt : -1 < n := by
      by_contra hle; push_neg at hle
      have : (n : ℝ) ≤ -1 := by exact_mod_cast hle
      nlinarith
    have hn0 : n = 0 := by omega
    subst hn0
    have ha0 : a.val = 0 := by exact_mod_cast (by simpa using hvalr : (a.val : ℝ) = 0)
    have := ZMod.natCast_zmod_val a
    rw [ha0] at this
    simpa using this.symm
  · rintro rfl; exact eChar_zero N

/-- Exact character orthogonality on `ZMod N`: `∑_n e_N(m n) = N` if `m = 0`, else `0`. -/
lemma sum_eChar_mul (N : ℕ) [NeZero N] (m : ZMod N) :
    ∑ n : ZMod N, eChar N (m * n) = if m = 0 then (N : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [eChar_zero, ZMod.card]
  · rw [if_neg hm]
    set S := ∑ n : ZMod N, eChar N (m * n)
    have hshift : eChar N m * S = S := by
      calc eChar N m * S
          = ∑ n : ZMod N, eChar N m * eChar N (m * n) := Finset.mul_sum _ _ _
        _ = ∑ n : ZMod N, eChar N (m * (n + 1)) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [← eChar_add]; congr 1; ring
        _ = S := Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun n => eChar N (m * n))
    have hne : eChar N m - 1 ≠ 0 := sub_ne_zero.mpr (mt (eChar_mul_eq_one_iff N m).mp hm)
    have hmul : (eChar N m - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Unnormalized discrete Fourier transform on `ZMod N`:
`x̂_k = ∑_n x_n e_N(-k n)`. -/
noncomputable def dft (N : ℕ) [NeZero N] (x : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  ∑ n : ZMod N, x n * eChar N (-(k * n))

/-- Inverse discrete Fourier transform on `ZMod N`:
`x_n = (1/N) ∑_k x̂_k e_N(k n)`. -/
noncomputable def idft (N : ℕ) [NeZero N] (y : ZMod N → ℂ) (n : ZMod N) : ℂ :=
  (1 / (N : ℂ)) * ∑ k : ZMod N, y k * eChar N (k * n)

/-- Circular convolution `(h ⋆ x)_n = ∑_m h_m x_{n - m}` on `ZMod N`. -/
noncomputable def circConv (N : ℕ) [NeZero N] (h x : ZMod N → ℂ) (n : ZMod N) : ℂ :=
  ∑ m : ZMod N, h m * x (n - m)

/-- Unit cyclic shift `(shift1 x)_n = x_{n - 1}` on `ZMod N`. -/
def shift1 (N : ℕ) (x : ZMod N → ℂ) (n : ZMod N) : ℂ := x (n - 1)

lemma shift1_iter (N : ℕ) (k : ℕ) (x : ZMod N → ℂ) (n : ZMod N) :
    (shift1 N)^[k] x n = x (n - (k : ZMod N)) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', shift1, ih]
    congr 1; push_cast; ring

lemma dft_idft_cancel (N : ℕ) [NeZero N] (x : ZMod N → ℂ) :
    idft N (dft N x) = x := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  funext n
  unfold idft dft
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ m : ZMod N,
      ∑ k : ZMod N, x m * eChar N (-(k * m)) * eChar N (k * n) =
        if n - m = 0 then (N : ℂ) * x m else 0 := by
    intro m
    calc ∑ k : ZMod N, x m * eChar N (-(k * m)) * eChar N (k * n)
        = x m * ∑ k : ZMod N, eChar N ((n - m) * k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_assoc, ← eChar_add]; congr 2; ring
      _ = x m * (if n - m = 0 then (N : ℂ) else 0) := by rw [sum_eChar_mul]
      _ = if n - m = 0 then (N : ℂ) * x m else 0 := by split_ifs <;> ring
  simp_rw [hinner]
  rw [Finset.sum_eq_single n]
  · simp [hN]
  · intro m _ hm
    rw [if_neg (sub_ne_zero.mpr hm.symm)]
  · intro h; exact (h (Finset.mem_univ n)).elim

lemma idft_dft_cancel (N : ℕ) [NeZero N] (y : ZMod N → ℂ) :
    dft N (idft N y) = y := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  funext k
  unfold dft idft
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ j : ZMod N,
      ∑ n : ZMod N, y j * (eChar N (j * n) * eChar N (-(k * n))) =
        if j - k = 0 then (N : ℂ) * y j else 0 := by
    intro j
    calc ∑ n : ZMod N, y j * (eChar N (j * n) * eChar N (-(k * n)))
        = y j * ∑ n : ZMod N, eChar N ((j - k) * n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← eChar_add]; congr 2; ring
      _ = y j * (if j - k = 0 then (N : ℂ) else 0) := by rw [sum_eChar_mul]
      _ = if j - k = 0 then (N : ℂ) * y j else 0 := by split_ifs <;> ring
  have hsub : ∑ j : ZMod N, ∑ n : ZMod N, y j * eChar N (j * n) * eChar N (-(k * n)) =
      ∑ j : ZMod N, if j - k = 0 then (N : ℂ) * y j else 0 :=
    Finset.sum_congr rfl fun j _ => by
      simpa [mul_assoc] using hinner j
  rw [hsub]
  rw [Finset.sum_eq_single k]
  · rw [if_pos (sub_self k), ← mul_assoc, one_div_mul_cancel hN, one_mul]
  · intro j _ hj
    rw [if_neg (sub_ne_zero.mpr hj)]
  · intro h; exact (h (Finset.mem_univ k)).elim

lemma dft_plancherel (N : ℕ) [NeZero N] (x y : ZMod N → ℂ) :
    ∑ k : ZMod N, dft N x k * starRingEnd ℂ (dft N y k) =
      (N : ℂ) * ∑ n : ZMod N, x n * starRingEnd ℂ (y n) := by
  unfold dft
  simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext n
    rw [Finset.sum_comm]
  have hinner : ∀ n m : ZMod N,
      ∑ k : ZMod N, x n * eChar N (-(k * n)) *
          (starRingEnd ℂ (y m) * starRingEnd ℂ (eChar N (-(k * m)))) =
        if m - n = 0 then (N : ℂ) * (x n * starRingEnd ℂ (y m)) else 0 := by
    intro n m
    calc ∑ k : ZMod N, x n * eChar N (-(k * n)) *
            (starRingEnd ℂ (y m) * starRingEnd ℂ (eChar N (-(k * m))))
        = x n * starRingEnd ℂ (y m) * ∑ k : ZMod N, eChar N ((m - n) * k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← eChar_neg, neg_neg]
          have he : eChar N (-(k * n)) * eChar N (k * m) = eChar N ((m - n) * k) := by
            rw [← eChar_add]; congr 1; ring
          linear_combination (x n * starRingEnd ℂ (y m)) * he
      _ = x n * starRingEnd ℂ (y m) * (if m - n = 0 then (N : ℂ) else 0) := by
          rw [sum_eChar_mul]
      _ = if m - n = 0 then (N : ℂ) * (x n * starRingEnd ℂ (y m)) else 0 := by
          split_ifs <;> ring
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ hm; rw [if_neg (sub_ne_zero.mpr hm)]
  · intro h; exact (h (Finset.mem_univ n)).elim

lemma dft_parseval_sq (N : ℕ) [NeZero N] (x : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖dft N x k‖ ^ 2 = (N : ℝ) * ∑ n : ZMod N, ‖x n‖ ^ 2 := by
  have hp := dft_plancherel N x x
  have hmul : ∀ z : ℂ, z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hmul] at hp
  exact_mod_cast hp

lemma dft_circConv (N : ℕ) [NeZero N] (h x : ZMod N → ℂ) (k : ZMod N) :
    dft N (circConv N h x) k = dft N h k * dft N x k := by
  unfold dft circConv
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  have hre : ∑ n : ZMod N, h m * x (n - m) * eChar N (-(k * n)) =
      ∑ r : ZMod N, h m * x r * eChar N (-(k * (r + m))) := by
    refine Fintype.sum_equiv (Equiv.subRight m) _ _ fun n => ?_
    simp [Equiv.subRight_apply]
  rw [hre]
  refine Finset.sum_congr rfl fun r _ => ?_
  have he : eChar N (-(k * (r + m))) = eChar N (-(k * m)) * eChar N (-(k * r)) := by
    rw [← eChar_add]; congr 1; ring
  rw [he]; ring

lemma dft_eChar_mode (N : ℕ) [NeZero N] (k₀ : ZMod N) (k : ZMod N) :
    dft N (fun n => eChar N (k₀ * n)) k = if k = k₀ then (N : ℂ) else 0 := by
  unfold dft
  have hrew : ∑ n : ZMod N, eChar N (k₀ * n) * eChar N (-(k * n)) =
      ∑ n : ZMod N, eChar N ((k₀ - k) * n) :=
    Finset.sum_congr rfl fun n _ => by rw [← eChar_add]; congr 1; ring
  rw [hrew, sum_eChar_mul]
  by_cases h : k = k₀
  · simp [h]
  · simp [h, sub_ne_zero.mpr (Ne.symm h)]

/-- **Theorem 1 (`dft_unitary_convolution_and_circulant_iff`)**:
1. Exact inversion (`idft ∘ dft = id`, `dft ∘ idft = id`) and Plancherel/Parseval identities.
2. Exact Convolution Theorem `dft (h ⋆ x) = dft h · dft x`.
3. Exact spectral-norm two-sided sandwich and Fourier-eigenmode sharpness:
   `m² ‖x‖₂² ≤ ‖h ⋆ x‖₂² ≤ M² ‖x‖₂²`, with `‖h ⋆ e_{k₀}‖₂² = ‖ĥ_{k₀}‖² · ‖e_{k₀}‖₂²`.
4. Exact **Translation-Equivariance Characterization (`CNN iff Circulant`)**:
   a `ℂ`-linear operator `L` commutes with `shift1` **if and only if** `L = circConv h`
   (uniquely `h = L δ_0`, simultaneously diagonalized by `eChar N (k * ·)`!). -/
theorem dft_unitary_convolution_and_circulant_iff {N : ℕ} [NeZero N] :
    (∀ x : ZMod N → ℂ, idft N (dft N x) = x) ∧
    (∀ y : ZMod N → ℂ, dft N (idft N y) = y) ∧
    (∀ x y : ZMod N → ℂ,
      ∑ k : ZMod N, dft N x k * starRingEnd ℂ (dft N y k) =
        (N : ℂ) * ∑ n : ZMod N, x n * starRingEnd ℂ (y n)) ∧
    (∀ x : ZMod N → ℂ,
      ∑ k : ZMod N, ‖dft N x k‖ ^ 2 = (N : ℝ) * ∑ n : ZMod N, ‖x n‖ ^ 2) ∧
    (∀ h x : ZMod N → ℂ, ∀ k : ZMod N,
      dft N (circConv N h x) k = dft N h k * dft N x k) ∧
    (∀ (h x : ZMod N → ℂ) (m M : ℝ),
      0 ≤ m → (∀ k, m ≤ ‖dft N h k‖) → (∀ k, ‖dft N h k‖ ≤ M) →
      m ^ 2 * ∑ n : ZMod N, ‖x n‖ ^ 2 ≤ ∑ n : ZMod N, ‖circConv N h x n‖ ^ 2 ∧
      ∑ n : ZMod N, ‖circConv N h x n‖ ^ 2 ≤ M ^ 2 * ∑ n : ZMod N, ‖x n‖ ^ 2) ∧
    (∀ (h : ZMod N → ℂ) (k₀ : ZMod N),
      (∀ n, circConv N h (fun j => eChar N (k₀ * j)) n = dft N h k₀ * eChar N (k₀ * n)) ∧
      ∑ n : ZMod N, ‖circConv N h (fun j => eChar N (k₀ * j)) n‖ ^ 2 =
        ‖dft N h k₀‖ ^ 2 * ∑ n : ZMod N, ‖eChar N (k₀ * n)‖ ^ 2) ∧
    (∀ L : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ),
      (∀ x, L (shift1 N x) = shift1 N (L x)) ↔
      ∃ h : ZMod N → ℂ, ∀ x, L x = circConv N h x) ∧
    (∀ L : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ),
      (∀ x, L (shift1 N x) = shift1 N (L x)) →
      ∀ k₀ : ZMod N, L (fun j => eChar N (k₀ * j)) =
        dft N (L (fun j => if j = 0 then 1 else 0)) k₀ • (fun j => eChar N (k₀ * j))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have heig : ∀ (h : ZMod N → ℂ) (k₀ : ZMod N) (n : ZMod N),
      circConv N h (fun j => eChar N (k₀ * j)) n = dft N h k₀ * eChar N (k₀ * n) := by
    intro h k₀ n
    unfold circConv dft
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have he : eChar N (k₀ * (n - m)) = eChar N (-(k₀ * m)) * eChar N (k₀ * n) := by
      rw [← eChar_add]; congr 1; ring
    dsimp only; rw [he]; ring
  have hiff : ∀ L : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ),
      (∀ x, L (shift1 N x) = shift1 N (L x)) ↔
      ∃ h : ZMod N → ℂ, ∀ x, L x = circConv N h x := by
    intro L
    constructor
    · intro hcomm
      have hcomm_iter : ∀ (k : ℕ) (x : ZMod N → ℂ),
          L ((shift1 N)^[k] x) = (shift1 N)^[k] (L x) := by
        intro k
        induction k with
        | zero => intro x; rfl
        | succ k ih =>
          intro x
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcomm, ih]
      let δ₀ : ZMod N → ℂ := fun j => if j = 0 then 1 else 0
      refine ⟨L δ₀, fun x => ?_⟩
      have hx_decomp : x = ∑ m : ZMod N, x m • (shift1 N)^[m.val] δ₀ := by
        funext j
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, shift1_iter, δ₀, ZMod.natCast_zmod_val]
        rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hm; simp [sub_eq_zero, hm.symm]
        · intro h; exact (h (Finset.mem_univ j)).elim
      conv_lhs => rw [hx_decomp, map_sum]
      funext n
      rw [Finset.sum_apply]
      simp_rw [map_smul, hcomm_iter, Pi.smul_apply, smul_eq_mul, shift1_iter, ZMod.natCast_zmod_val]
      unfold circConv
      refine Fintype.sum_equiv (Equiv.subLeft n) _ _ fun m => ?_
      simp [Equiv.subLeft_apply, mul_comm]
    · rintro ⟨h, hL⟩ x
      rw [hL, hL]
      funext n
      unfold circConv shift1
      refine Finset.sum_congr rfl fun m _ => by congr 2; ring
  refine ⟨dft_idft_cancel N, idft_dft_cancel N, dft_plancherel N, dft_parseval_sq N,
    dft_circConv N, ?_, ?_, hiff, ?_⟩
  · intro h x m M hm hlo hhi
    have hpx := dft_parseval_sq N x
    have hpc := dft_parseval_sq N (circConv N h x)
    have hconv_norm : ∑ k : ZMod N, ‖dft N (circConv N h x) k‖ ^ 2 =
        ∑ k : ZMod N, ‖dft N h k‖ ^ 2 * ‖dft N x k‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ => by rw [dft_circConv, norm_mul, mul_pow]
    rw [hconv_norm] at hpc
    constructor
    · have hle : m ^ 2 * ∑ k : ZMod N, ‖dft N x k‖ ^ 2 ≤
          ∑ k : ZMod N, ‖dft N h k‖ ^ 2 * ‖dft N x k‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact pow_le_pow_left₀ hm (hlo k) 2
      have : (N : ℝ) * (m ^ 2 * ∑ n : ZMod N, ‖x n‖ ^ 2) ≤
          (N : ℝ) * ∑ n : ZMod N, ‖circConv N h x n‖ ^ 2 := by
        nlinarith
      exact le_of_mul_le_mul_left this hNpos
    · have hle : ∑ k : ZMod N, ‖dft N h k‖ ^ 2 * ‖dft N x k‖ ^ 2 ≤
          M ^ 2 * ∑ k : ZMod N, ‖dft N x k‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact pow_le_pow_left₀ (norm_nonneg _) (hhi k) 2
      have : (N : ℝ) * ∑ n : ZMod N, ‖circConv N h x n‖ ^ 2 ≤
          (N : ℝ) * (M ^ 2 * ∑ n : ZMod N, ‖x n‖ ^ 2) := by
        nlinarith
      exact le_of_mul_le_mul_left this hNpos
  · intro h k₀
    refine ⟨heig h k₀, ?_⟩
    simp_rw [heig h k₀, norm_mul, mul_pow, ← Finset.mul_sum]
  · intro L hcomm k₀
    let δ₀ : ZMod N → ℂ := fun j => if j = 0 then 1 else 0
    have hker : ∀ x, L x = circConv N (L δ₀) x := by
      have hcomm_iter : ∀ (k : ℕ) (x : ZMod N → ℂ),
          L ((shift1 N)^[k] x) = (shift1 N)^[k] (L x) := by
        intro k
        induction k with
        | zero => intro x; rfl
        | succ k ih =>
          intro x
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcomm, ih]
      intro x
      have hx_decomp : x = ∑ m : ZMod N, x m • (shift1 N)^[m.val] δ₀ := by
        funext j
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, shift1_iter, δ₀, ZMod.natCast_zmod_val]
        rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hm; simp [sub_eq_zero, hm.symm]
        · intro h; exact (h (Finset.mem_univ j)).elim
      conv_lhs => rw [hx_decomp, map_sum]
      funext n
      rw [Finset.sum_apply]
      simp_rw [map_smul, hcomm_iter, Pi.smul_apply, smul_eq_mul, shift1_iter, ZMod.natCast_zmod_val]
      unfold circConv
      refine Fintype.sum_equiv (Equiv.subLeft n) _ _ fun m => ?_
      simp [Equiv.subLeft_apply, mul_comm]
    rw [hker]
    funext n
    simpa [Pi.smul_apply, smul_eq_mul] using heig (L δ₀) k₀ n

/-! ### 2. Donoho–Stark Discrete Uncertainty Principle & Exact Divisor-Comb Tightness -/

/-- Support cardinality of a function on `ZMod N`. -/
noncomputable def zSuppCard {N : ℕ} [NeZero N] (x : ZMod N → ℂ) : ℕ :=
  letI := Classical.decPred fun n : ZMod N => x n ≠ 0
  (Finset.univ.filter fun n : ZMod N => x n ≠ 0).card

/-- Divisor Dirac comb on `ZMod N`: indicator of `d ∣ n.val`. -/
def diracComb (N d : ℕ) (n : ZMod N) : ℂ :=
  if d ∣ n.val then 1 else 0

/-- **Theorem 2 (`donoho_stark_uncertainty_and_tightness`)**:
1. **Donoho–Stark Discrete Uncertainty Principle**: for every nonzero `x : ZMod N → ℂ`,
   `N ≤ |supp x| · |supp (dft N x)|` and AM-GM corollary `2 √N ≤ |supp x| + |supp (dft N x)|`.
2. **Exact Tightness on Every Divisor Dirac Comb (`N = m * d`, `m, d ≥ 1`)**:
   `|supp comb| = m`, `|supp (dft N comb)| = d`, and `|supp comb| · |supp (dft N comb)| = N`! -/
theorem donoho_stark_uncertainty_and_tightness {N : ℕ} [NeZero N] :
    (∀ x : ZMod N → ℂ, (∃ n, x n ≠ 0) →
      N ≤ zSuppCard x * zSuppCard (dft N x) ∧
      2 * Real.sqrt (N : ℝ) ≤ (zSuppCard x : ℝ) + (zSuppCard (dft N x) : ℝ)) ∧
    (∀ m d : ℕ, 0 < m → 0 < d → N = m * d →
      zSuppCard (diracComb N d) = m ∧
      zSuppCard (dft N (diracComb N d)) = d ∧
      zSuppCard (diracComb N d) * zSuppCard (dft N (diracComb N d)) = N) := by
  constructor
  · intro x ⟨n₀, hn₀⟩
    classical
    set S := Finset.univ.filter fun n : ZMod N => x n ≠ 0
    set T := Finset.univ.filter fun k : ZMod N => dft N x k ≠ 0
    have hEx_pos : 0 < ∑ n : ZMod N, ‖x n‖ ^ 2 := by
      have hpos : 0 < ‖x n₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn₀)
      exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun n _ => sq_nonneg ‖x n‖) (Finset.mem_univ n₀))
    have hpt : ∀ k : ZMod N, ‖dft N x k‖ ^ 2 ≤ (S.card : ℝ) * ∑ n : ZMod N, ‖x n‖ ^ 2 := by
      intro k
      have hdft_S : dft N x k = ∑ n ∈ S, x n * eChar N (-(k * n)) := by
        unfold dft
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun n _ hn => ?_
        have hzero : x n = 0 := by
          by_contra hne
          exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hne⟩)
        simp [hzero]
      have htri : ‖dft N x k‖ ≤ ∑ n ∈ S, ‖x n‖ := by
        rw [hdft_S]
        calc ‖∑ n ∈ S, x n * eChar N (-(k * n))‖
            ≤ ∑ n ∈ S, ‖x n * eChar N (-(k * n))‖ := norm_sum_le _ _
          _ = ∑ n ∈ S, ‖x n‖ := Finset.sum_congr rfl fun n _ => by rw [norm_mul, norm_eChar, mul_one]
      have hcs : (∑ n ∈ S, ‖x n‖) ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ S, ‖x n‖ ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun n => ‖x n‖)
      have hsub : ∑ n ∈ S, ‖x n‖ ^ 2 ≤ ∑ n : ZMod N, ‖x n‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      calc ‖dft N x k‖ ^ 2
          ≤ (∑ n ∈ S, ‖x n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (S.card : ℝ) * ∑ n ∈ S, ‖x n‖ ^ 2 := hcs
        _ ≤ (S.card : ℝ) * ∑ n : ZMod N, ‖x n‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
    have hparseval_T : (N : ℝ) * ∑ n : ZMod N, ‖x n‖ ^ 2 = ∑ k ∈ T, ‖dft N x k‖ ^ 2 := by
      rw [← dft_parseval_sq N x]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      have hzero : dft N x k = 0 := by
        by_contra hne
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      simp [hzero]
    have hineq_r : (N : ℝ) * ∑ n : ZMod N, ‖x n‖ ^ 2 ≤
        ((S.card * T.card : ℕ) : ℝ) * ∑ n : ZMod N, ‖x n‖ ^ 2 := by
      rw [hparseval_T]
      calc ∑ k ∈ T, ‖dft N x k‖ ^ 2
          ≤ ∑ _k ∈ T, (S.card : ℝ) * ∑ n : ZMod N, ‖x n‖ ^ 2 := Finset.sum_le_sum fun k _ => hpt k
        _ = (T.card : ℝ) * ((S.card : ℝ) * ∑ n : ZMod N, ‖x n‖ ^ 2) := by simp
        _ = ((S.card * T.card : ℕ) : ℝ) * ∑ n : ZMod N, ‖x n‖ ^ 2 := by push_cast; ring
    have hmul_r : (N : ℝ) ≤ ((S.card * T.card : ℕ) : ℝ) :=
      le_of_mul_le_mul_right hineq_r hEx_pos
    have hmul_nat : N ≤ S.card * T.card := by exact_mod_cast hmul_r
    have hS_eq : zSuppCard x = S.card := by unfold zSuppCard; congr 1; ext n; simp [S]
    have hT_eq : zSuppCard (dft N x) = T.card := by unfold zSuppCard; congr 1; ext k; simp [T]
    rw [hS_eq, hT_eq]
    refine ⟨hmul_nat, ?_⟩
    have hsq : (2 * Real.sqrt (N : ℝ)) ^ 2 ≤ ((S.card : ℝ) + (T.card : ℝ)) ^ 2 := by
      have hsqN : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
      have hmul' : (N : ℝ) ≤ (S.card : ℝ) * (T.card : ℝ) := by exact_mod_cast hmul_nat
      nlinarith [sq_nonneg ((S.card : ℝ) - (T.card : ℝ))]
    nlinarith [Real.sqrt_nonneg (N : ℝ), Nat.cast_nonneg (α := ℝ) S.card,
      Nat.cast_nonneg (α := ℝ) T.card]
  · intro m d hm hd hN
    classical
    have hsupp_comb : zSuppCard (diracComb N d) = m := by
      have hbij : (Finset.univ.filter fun n : ZMod N => diracComb N d n ≠ 0).card =
          (Finset.range m).card := by
        refine Finset.card_bij (fun n _ => n.val / d) ?_ ?_ ?_
        · intro n hn
          have hdvd : d ∣ n.val := by
            have := (Finset.mem_filter.mp hn).2
            unfold diracComb at this
            by_contra hnot; simp [hnot] at this
          refine Finset.mem_range.mpr ?_
          have hlt : n.val < m * d := hN ▸ n.val_lt
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        · intro n₁ hn₁ n₂ hn₂ heq
          have h1 : d ∣ n₁.val := by
            have := (Finset.mem_filter.mp hn₁).2; unfold diracComb at this
            by_contra hnot; simp [hnot] at this
          have h2 : d ∣ n₂.val := by
            have := (Finset.mem_filter.mp hn₂).2; unfold diracComb at this
            by_contra hnot; simp [hnot] at this
          dsimp only at heq
          have hveq : n₁.val = n₂.val := by
            rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
          rw [← ZMod.natCast_zmod_val n₁, ← ZMod.natCast_zmod_val n₂, hveq]
        · intro j hj
          have hjlt : j < m := Finset.mem_range.mp hj
          let n : ZMod N := ((j * d : ℕ) : ZMod N)
          have hval : n.val = j * d := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
            rw [hN]; exact Nat.mul_lt_mul_of_pos_right hjlt hd
          refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, ?_⟩, ?_⟩
          · unfold diracComb; simp [hval]
          · simp [hval, Nat.mul_div_cancel _ hd]
      unfold zSuppCard
      convert hbij.trans (Finset.card_range m) using 2
      ext n; simp
    have hdft_comb : ∀ k : ZMod N,
        dft N (diracComb N d) k = if m ∣ k.val then (m : ℂ) else 0 := by
      intro k
      have hsum_j : dft N (diracComb N d) k =
          ∑ j ∈ Finset.range m, eChar N (-(k * ((j * d : ℕ) : ZMod N))) := by
        unfold dft
        calc ∑ n : ZMod N, diracComb N d n * eChar N (-(k * n))
            = ∑ n ∈ Finset.univ.filter (fun n : ZMod N => d ∣ n.val), eChar N (-(k * n)) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun n _ => by unfold diracComb; split_ifs <;> simp
          _ = ∑ j ∈ Finset.range m, eChar N (-(k * ((j * d : ℕ) : ZMod N))) := by
              refine Finset.sum_bij (fun n _ => n.val / d) ?_ ?_ ?_ ?_
              · intro n hn
                have := (Finset.mem_filter.mp hn).2
                have hlt : n.val < m * d := hN ▸ n.val_lt
                exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
              · intro n₁ hn₁ n₂ hn₂ heq
                dsimp only at heq
                have h1 := (Finset.mem_filter.mp hn₁).2
                have h2 := (Finset.mem_filter.mp hn₂).2
                have hveq : n₁.val = n₂.val := by
                  rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
                rw [← ZMod.natCast_zmod_val n₁, ← ZMod.natCast_zmod_val n₂, hveq]
              · intro j hj
                have hjlt : j < m := Finset.mem_range.mp hj
                let n : ZMod N := ((j * d : ℕ) : ZMod N)
                have hval : n.val = j * d := by
                  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
                  rw [hN]; exact Nat.mul_lt_mul_of_pos_right hjlt hd
                exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, by simp [hval]⟩,
                  by simp [hval, Nat.mul_div_cancel _ hd]⟩
              · intro n hn
                have h1 := (Finset.mem_filter.mp hn).2
                have hmul : (n.val / d) * d = n.val := Nat.div_mul_cancel h1
                rw [hmul, ZMod.natCast_zmod_val]
      rw [hsum_j]
      let r : ℂ := eChar N (-(k * (d : ZMod N)))
      have hpow : ∀ j : ℕ, eChar N (-(k * ((j * d : ℕ) : ZMod N))) = r ^ j := by
        intro j
        induction j with
        | zero => simp [r, eChar_zero]
        | succ j ih =>
          rw [pow_succ, ← ih]
          dsimp only [r]
          rw [← eChar_add]; congr 1; push_cast; ring
      simp_rw [hpow]
      have hkd_zero : (-(k * (d : ZMod N))) = 0 ↔ m ∣ k.val := by
        rw [neg_eq_zero, show k * (d : ZMod N) = ((k.val * d : ℕ) : ZMod N) by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val], ZMod.natCast_eq_zero_iff]
        constructor
        · rintro ⟨q, hq⟩
          exact ⟨q, Nat.eq_of_mul_eq_mul_right hd (by
            calc k.val * d = N * q := hq
              _ = m * d * q := by rw [hN]
              _ = m * q * d := by ring)⟩
        · rintro ⟨q, hq⟩
          exact ⟨q, by
            calc k.val * d = (m * q) * d := by rw [hq]
              _ = (m * d) * q := by ring
              _ = N * q := by rw [← hN]⟩
      by_cases hdiv : m ∣ k.val
      · rw [if_pos hdiv]
        have hr1 : r = 1 := (eChar_mul_eq_one_iff N _).mpr (hkd_zero.mpr hdiv)
        simp [hr1]
      · rw [if_neg hdiv]
        have hrne : r ≠ 1 := fun h => hdiv (hkd_zero.mp ((eChar_mul_eq_one_iff N _).mp h))
        have hrm : r ^ m = 1 := by
          rw [← hpow m]
          have hmd : ((m * d : ℕ) : ZMod N) = 0 := by rw [← hN]; simp
          rw [hmd, mul_zero, neg_zero, eChar_zero]
        rw [geom_sum_eq hrne, hrm, sub_self, zero_div]
    have hsupp_dft : zSuppCard (dft N (diracComb N d)) = d := by
      have hbij : (Finset.univ.filter fun k : ZMod N => dft N (diracComb N d) k ≠ 0).card =
          (Finset.range d).card := by
        refine Finset.card_bij (fun k _ => k.val / m) ?_ ?_ ?_
        · intro k hk
          have hmne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
          have hdiv : m ∣ k.val := by
            have := (Finset.mem_filter.mp hk).2
            rw [hdft_comb] at this
            by_contra hnot; simp [hnot] at this
          have hlt : k.val < d * m := by rw [mul_comm, ← hN]; exact k.val_lt
          exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 : m ∣ k₁.val := by
            have := (Finset.mem_filter.mp hk₁).2; rw [hdft_comb] at this
            by_contra hnot; simp [hnot] at this
          have h2 : m ∣ k₂.val := by
            have := (Finset.mem_filter.mp hk₂).2; rw [hdft_comb] at this
            by_contra hnot; simp [hnot] at this
          dsimp only at heq
          have hveq : k₁.val = k₂.val := by
            rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
          rw [← ZMod.natCast_zmod_val k₁, ← ZMod.natCast_zmod_val k₂, hveq]
        · intro j hj
          have hjlt : j < d := Finset.mem_range.mp hj
          let k : ZMod N := ((j * m : ℕ) : ZMod N)
          have hval : k.val = j * m := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
            rw [hN, mul_comm m d]; exact Nat.mul_lt_mul_of_pos_right hjlt hm
          refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, ?_⟩
          · rw [hdft_comb, if_pos (by simp [hval])]
            exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
          · simp [hval, Nat.mul_div_cancel _ hm]
      unfold zSuppCard
      have hfeq : (Finset.univ.filter fun n : ZMod N => dft N (diracComb N d) n ≠ 0) =
          (Finset.univ.filter fun k : ZMod N => dft N (diracComb N d) k ≠ 0) := by
        ext k; simp
      convert hbij.trans (Finset.card_range d) using 2
      ext k; simp
    exact ⟨hsupp_comb, hsupp_dft, by rw [hsupp_comb, hsupp_dft, hN]⟩

/-! ### 3. Shannon–Nyquist Aliasing Folding, FNO Truncation & NeRF NTK -/

/-- Stride-`s` subsampling `sub x r = x (s · r.val)` from `ZMod N` to `ZMod M` (`N = s * M`). -/
def subSample (N s M : ℕ) (x : ZMod N → ℂ) (r : ZMod M) : ℂ :=
  x ((s * r.val : ℕ) : ZMod N)

/-- FNO spectral projection onto a kept mode set `K : Finset (ZMod N)`. -/
noncomputable def fnoProj (N : ℕ) [NeZero N] (K : Finset (ZMod N)) (x : ZMod N → ℂ) : ZMod N → ℂ :=
  idft N fun k => if k ∈ K then dft N x k else 0

/-- 1D random Fourier / NeRF positional encoding `γ(x) = (cos(b_j x), sin(b_j x))`. -/
noncomputable def nerfEnc {m : ℕ} (b : Fin m → ℝ) (x : ℝ) : Fin m → ℝ × ℝ :=
  fun j => (Real.cos (b j * x), Real.sin (b j * x))

/-- Inner product of two NeRF encodings. -/
noncomputable def nerfDot {m : ℕ} (u v : Fin m → ℝ × ℝ) : ℝ :=
  ∑ j : Fin m, ((u j).1 * (v j).1 + (u j).2 * (v j).2)

/-- **Theorem 3 (`nyquist_aliasing_folding_and_fno_truncation`)**:
1. **Exact Stride-`s` Spectral Folding (Poisson Summation)** for `N = s * M` (`s, M ≥ 1`):
   `dft M (subSample x) q = (1/s) ∑_{j : Fin s} dft N x (q.val + j.val * M)`.
2. **Unified Exact Shannon–Nyquist Recovery**: for **any** band `B : Finset (ZMod N)` containing
   at most one representative per residue class mod `M` (covers low-pass, symmetric Nyquist, and
   bandpass!), if `∀ k ∉ B, dft N x k = 0`, then `∀ k ∈ B, dft N x k = s * dft M (subSample x) (k.val)`
   and `x` is reconstructed identically from `subSample x`!
3. **Exact Aliasing Collision (`s ≥ 2`)**: `u(n) = e_N(q · n)` and `v(n) = e_N((q + M) · n)` are
   orthogonal on `ZMod N` (`⟪u, v⟫ = 0`, `‖u - v‖₂² = 2N`), yet `subSample u = subSample v`!
4. **FNO Spectral Projection** (`P² = P`, `P* = P`, Pythagorean split, exact `L²` residual
   `‖x - P_K x‖₂² = (1/N) ∑_{k ∉ K} ‖x̂_k‖²`).
5. **NeRF Shift-Invariant Kernel**: `⟪γ(x), γ(y)⟫ = ∑_j cos(b_j (x - y))`, constant norm `m`. -/
theorem nyquist_aliasing_folding_and_fno_truncation :
    (∀ {N s M : ℕ} [NeZero N] [NeZero M] (hs : 0 < s) (hN : N = s * M)
      (x : ZMod N → ℂ) (q : ZMod M),
      dft M (subSample N s M x) q =
        (1 / (s : ℂ)) * ∑ j : Fin s, dft N x ((q.val + j.val * M : ℕ) : ZMod N)) ∧
    (∀ {N s M : ℕ} [NeZero N] [NeZero M] (hs : 0 < s) (hN : N = s * M)
      (B : Finset (ZMod N))
      (hband : ∀ k₁ ∈ B, ∀ k₂ ∈ B, k₁.val % M = k₂.val % M → k₁ = k₂)
      (x : ZMod N → ℂ),
      (∀ k, k ∉ B → dft N x k = 0) →
      (∀ k ∈ B, dft N x k = (s : ℂ) * dft M (subSample N s M x) (k.val : ZMod M)) ∧
      (∀ n : ZMod N,
        x n = (1 / (M : ℂ)) * ∑ k ∈ B,
          dft M (subSample N s M x) (k.val : ZMod M) * eChar N (k * n))) ∧
    (∀ {N s M : ℕ} [NeZero N] [NeZero M] (hs : 2 ≤ s) (hN : N = s * M) (q : ZMod M),
      let u : ZMod N → ℂ := fun n => eChar N ((q.val : ZMod N) * n)
      let v : ZMod N → ℂ := fun n => eChar N (((q.val + M : ℕ) : ZMod N) * n)
      subSample N s M u = subSample N s M v ∧
      ∑ n : ZMod N, u n * starRingEnd ℂ (v n) = 0 ∧
      ∑ n : ZMod N, ‖u n - v n‖ ^ 2 = 2 * (N : ℝ)) ∧
    (∀ {N : ℕ} [NeZero N] (K : Finset (ZMod N)) (x y : ZMod N → ℂ),
      fnoProj N K (fnoProj N K x) = fnoProj N K x ∧
      ∑ n : ZMod N, fnoProj N K x n * starRingEnd ℂ (y n) =
        ∑ n : ZMod N, x n * starRingEnd ℂ (fnoProj N K y n) ∧
      ∑ n : ZMod N, ‖x n - fnoProj N K x n‖ ^ 2 =
        (1 / (N : ℝ)) * ∑ k ∈ Finset.univ.filter (· ∉ K), ‖dft N x k‖ ^ 2 ∧
      ∑ n : ZMod N, ‖x n‖ ^ 2 =
        ∑ n : ZMod N, ‖fnoProj N K x n‖ ^ 2 + ∑ n : ZMod N, ‖x n - fnoProj N K x n‖ ^ 2) ∧
    (∀ {m : ℕ} (b : Fin m → ℝ) (x y : ℝ),
      nerfDot (nerfEnc b x) (nerfEnc b y) = ∑ j : Fin m, Real.cos (b j * (x - y)) ∧
      nerfDot (nerfEnc b x) (nerfEnc b x) = (m : ℝ)) := by
  have hfold : ∀ {N s M : ℕ} [NeZero N] [NeZero M] (hs : 0 < s) (hN : N = s * M)
      (x : ZMod N → ℂ) (q : ZMod M),
      dft M (subSample N s M x) q =
        (1 / (s : ℂ)) * ∑ j : Fin s, dft N x ((q.val + j.val * M : ℕ) : ZMod N) := by
    intro N s M _ _ hs hN x q
    have hMpos : 0 < M := NeZero.pos M
    have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
    have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hNC : (N : ℂ) = (s : ℂ) * (M : ℂ) := by exact_mod_cast hN
    -- Express subSample via idft N (dft N x) and split index k = p + j * M
    have hsub_eq : ∀ r : ZMod M,
        subSample N s M x r =
          idft M (fun p => (1 / (s : ℂ)) *
            ∑ j : Fin s, dft N x ((p.val + j.val * M : ℕ) : ZMod N)) r := by
      intro r
      have hinv := congr_fun (dft_idft_cancel N x) ((s * r.val : ℕ) : ZMod N)
      change x ((s * r.val : ℕ) : ZMod N) = _
      rw [← hinv]
      unfold idft
      let e : ZMod M × Fin s ≃ ZMod N :=
        { toFun := fun ⟨p, j⟩ => ((p.val + j.val * M : ℕ) : ZMod N)
          invFun := fun k =>
            (((k.val % M : ℕ) : ZMod M),
             ⟨k.val / M, by
               have hlt : k.val < s * M := hN ▸ k.val_lt
               exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩)
          left_inv := fun ⟨p, j⟩ => by
            have hlt : p.val + j.val * M < N := by
              rw [hN]
              have hp : p.val < M := p.val_lt
              have hj : j.val + 1 ≤ s := j.isLt
              calc p.val + j.val * M < M + j.val * M := by omega
                _ = (j.val + 1) * M := by ring
                _ ≤ s * M := Nat.mul_le_mul_right M hj
            have hval : ((p.val + j.val * M : ℕ) : ZMod N).val = p.val + j.val * M := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
            apply Prod.ext
            · dsimp only
              rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.val_lt,
                ZMod.natCast_zmod_val]
            · apply Fin.ext
              dsimp only
              rw [hval, Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt p.val_lt, zero_add]
          right_inv := fun k => by
            have hmod_lt : k.val % M < M := Nat.mod_lt _ hMpos
            have hvm : ((k.val % M : ℕ) : ZMod M).val = k.val % M := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmod_lt]
            dsimp only
            rw [hvm, mul_comm (k.val / M) M, Nat.mod_add_div, ZMod.natCast_zmod_val] }
      have hre := (Fintype.sum_equiv e
        (fun pj : ZMod M × Fin s =>
          dft N x (e pj) * eChar N (e pj * ((s * r.val : ℕ) : ZMod N)))
        (fun k : ZMod N => dft N x k * eChar N (k * ((s * r.val : ℕ) : ZMod N)))
        (fun _ => rfl)).symm
      rw [hre, Fintype.sum_prod_type]
      have hchar : ∀ (p : ZMod M) (j : Fin s),
          eChar N (((p.val + j.val * M : ℕ) : ZMod N) * ((s * r.val : ℕ) : ZMod N)) =
            eChar M (p * r) := by
        intro p j
        rw [← Nat.cast_mul, eChar_natCast]
        have hpr : eChar M (p * r) =
            Complex.exp (2 * Real.pi * Complex.I * ((p.val * r.val : ℕ) : ℂ) / (M : ℂ)) := by
          have : p * r = ((p.val * r.val : ℕ) : ZMod M) := by
            push_cast; simp
          rw [this, eChar_natCast]
        rw [hpr]
        have hsplit : 2 * ↑Real.pi * I * (((p.val + j.val * M) * (s * r.val) : ℕ) : ℂ) / (N : ℂ) =
            2 * ↑Real.pi * I * ((p.val * r.val : ℕ) : ℂ) / (M : ℂ) +
            ((j.val * r.val : ℕ) : ℂ) * (2 * ↑Real.pi * I) := by
          rw [hNC]; push_cast; field_simp [hsC, hMC]
        rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      have hpull : ∑ p : ZMod M, ∑ j : Fin s,
          dft N x (e (p, j)) * eChar N (e (p, j) * ((s * r.val : ℕ) : ZMod N)) =
          ∑ p : ZMod M, (∑ j : Fin s, dft N x ((p.val + j.val * M : ℕ) : ZMod N)) *
            eChar M (p * r) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by
          change dft N x ((p.val + j.val * M : ℕ) : ZMod N) *
              eChar N (((p.val + j.val * M : ℕ) : ZMod N) * ((s * r.val : ℕ) : ZMod N)) = _
          rw [hchar p j]
      rw [hpull]
      rw [hNC]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      field_simp [hsC, hMC]
    have hfun : subSample N s M x =
        idft M (fun p => (1 / (s : ℂ)) *
          ∑ j : Fin s, dft N x ((p.val + j.val * M : ℕ) : ZMod N)) := funext hsub_eq
    rw [hfun, idft_dft_cancel]
  refine ⟨hfold, ?_, ?_, ?_, ?_⟩
  -- 2. Unified exact Shannon–Nyquist recovery
  · intro N s M _ _ hs hN B hband x hzero
    have hMpos : 0 < M := NeZero.pos M
    have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
    have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hrec_coeff : ∀ k ∈ B,
        dft N x k = (s : ℂ) * dft M (subSample N s M x) (k.val : ZMod M) := by
      intro k hk
      rw [hfold hs hN x (k.val : ZMod M)]
      have hval_mod : ((k.val : ZMod M).val) = k.val % M := ZMod.val_natCast (n := M) k.val
      let j₀ : Fin s := ⟨k.val / M, by
        have hlt : k.val < s * M := hN ▸ k.val_lt
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      rw [Finset.sum_eq_single j₀]
      · have heq : ((k.val : ZMod M).val + j₀.val * M : ℕ) = k.val := by
          dsimp only [j₀]; rw [hval_mod, mul_comm (k.val / M) M, Nat.mod_add_div]
        rw [heq, ZMod.natCast_zmod_val, ← mul_assoc, mul_one_div_cancel hsC, one_mul]
      · intro j _ hj
        let k' : ZMod N := (((k.val : ZMod M).val + j.val * M : ℕ) : ZMod N)
        have hk'_not : k' ∉ B := by
          intro hk'B
          have hlt' : (k.val : ZMod M).val + j.val * M < N := by
            conv_rhs => rw [hN]
            have hp : (k.val : ZMod M).val < M := (k.val : ZMod M).val_lt
            have hjs : j.val + 1 ≤ s := j.isLt
            calc (k.val : ZMod M).val + j.val * M < M + j.val * M := by omega
              _ = (j.val + 1) * M := by ring
              _ ≤ s * M := Nat.mul_le_mul_right M hjs
          have hvk' : k'.val = (k.val : ZMod M).val + j.val * M := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt']
          have hmod_eq : k'.val % M = k.val % M := by
            rw [hvk', Nat.add_mul_mod_self_right, hval_mod, Nat.mod_mod]
          have hkeq : k' = k := hband k' hk'B k hk hmod_eq
          have hj_eq : j.val = j₀.val := by
            have := congr_arg ZMod.val hkeq
            rw [hvk', hval_mod] at this
            have hd := congr_arg (· / M) this
            dsimp only at hd
            rw [Nat.add_mul_div_right _ _ hMpos,
                Nat.div_eq_of_lt (Nat.mod_lt _ hMpos), zero_add] at hd
            exact hd
          exact hj (Fin.ext hj_eq)
        exact hzero k' hk'_not
      · intro h; exact (h (Finset.mem_univ j₀)).elim
    refine ⟨hrec_coeff, fun n => ?_⟩
    have hinv := congr_fun (dft_idft_cancel N x) n
    rw [← hinv]
    unfold idft
    have hsumB : ∑ k : ZMod N, dft N x k * eChar N (k * n) =
        ∑ k ∈ B, dft N x k * eChar N (k * n) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ B) fun k _ hk => by simp [hzero k hk]
    rw [hsumB]
    have hrep : ∑ k ∈ B, dft N x k * eChar N (k * n) =
        (s : ℂ) * ∑ k ∈ B, dft M (subSample N s M x) (k.val : ZMod M) * eChar N (k * n) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => by rw [hrec_coeff k hk, mul_assoc]
    rw [hrep, ← mul_assoc]
    have hNC : (N : ℂ) = (s : ℂ) * (M : ℂ) := by exact_mod_cast hN
    rw [hNC]; field_simp [hsC, hMC]
  -- 3. Exact aliasing collision
  · intro N s M _ _ hs hN q u v
    have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNC : (N : ℂ) = (s : ℂ) * (M : ℂ) := by exact_mod_cast hN
    have hsub : subSample N s M u = subSample N s M v := by
      funext r
      dsimp only [subSample, u, v]
      rw [← Nat.cast_mul, ← Nat.cast_mul, eChar_natCast, eChar_natCast]
      have hsplit : 2 * ↑Real.pi * I * (((q.val + M) * (s * r.val) : ℕ) : ℂ) / (N : ℂ) =
          2 * ↑Real.pi * I * ((q.val * (s * r.val) : ℕ) : ℂ) / (N : ℂ) +
          ((r.val : ℕ) : ℂ) * (2 * ↑Real.pi * I) := by
        rw [hNC]; push_cast; field_simp [hsC, hMC]
      rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have hMne0 : ((M : ℕ) : ZMod N) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff, hN]
      intro ⟨t, ht⟩
      have hMpos : 0 < M := NeZero.pos M
      have ht1 : 1 = s * t := Nat.eq_of_mul_eq_mul_right hMpos (by
        calc 1 * M = M := by ring
          _ = s * M * t := ht
          _ = s * t * M := by ring)
      rcases t with _ | t
      · simp at ht1
      · nlinarith
    have horth : ∑ n : ZMod N, u n * starRingEnd ℂ (v n) = 0 := by
      have hrew : ∑ n : ZMod N, u n * starRingEnd ℂ (v n) =
          ∑ n : ZMod N, eChar N ((-((M : ℕ) : ZMod N)) * n) :=
        Finset.sum_congr rfl fun n _ => by
          dsimp only [u, v]
          rw [← eChar_neg, ← eChar_add]; congr 1; push_cast; ring
      rw [hrew, sum_eChar_mul, if_neg (neg_ne_zero.mpr hMne0)]
    have hdiff : ∑ n : ZMod N, ‖u n - v n‖ ^ 2 = 2 * (N : ℝ) := by
      have hpt : ∀ n : ZMod N, ((‖u n - v n‖ ^ 2 : ℝ) : ℂ) =
          2 - (u n * starRingEnd ℂ (v n) + v n * starRingEnd ℂ (u n)) := by
        intro n
        have hmul : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hu1 : u n * starRingEnd ℂ (u n) = 1 := by
          rw [← hmul, norm_eChar]; norm_num
        have hv1 : v n * starRingEnd ℂ (v n) = 1 := by
          rw [← hmul, norm_eChar]; norm_num
        rw [hmul, map_sub]
        linear_combination hu1 + hv1
      have hsumc : ((∑ n : ZMod N, ‖u n - v n‖ ^ 2 : ℝ) : ℂ) = ((2 * (N : ℝ) : ℝ) : ℂ) := by
        have hcast : ((∑ n : ZMod N, ‖u n - v n‖ ^ 2 : ℝ) : ℂ) =
            ∑ n : ZMod N, ((‖u n - v n‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast]
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have horth2 : ∑ n : ZMod N, v n * starRingEnd ℂ (u n) = 0 := by
          have := congr_arg (starRingEnd ℂ) horth
          simpa [map_sum, map_mul, mul_comm] using this
        rw [horth, horth2]
        rw [add_zero, sub_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        push_cast; ring
      exact_mod_cast hsumc
    exact ⟨hsub, horth, hdiff⟩
  -- 4. FNO spectral mode-truncation projection
  · intro N _ K x y
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hdft_P : ∀ z k, dft N (fnoProj N K z) k = if k ∈ K then dft N z k else 0 := by
      intro z k; unfold fnoProj; rw [idft_dft_cancel]
    have hidem : fnoProj N K (fnoProj N K x) = fnoProj N K x := by
      unfold fnoProj
      congr 1; funext k
      rw [idft_dft_cancel]
      split_ifs <;> rfl
    have hself : ∑ n : ZMod N, fnoProj N K x n * starRingEnd ℂ (y n) =
        ∑ n : ZMod N, x n * starRingEnd ℂ (fnoProj N K y n) := by
      have h1 := dft_plancherel N (fnoProj N K x) y
      have h2 := dft_plancherel N x (fnoProj N K y)
      have heq : ∑ k : ZMod N, dft N (fnoProj N K x) k * starRingEnd ℂ (dft N y k) =
          ∑ k : ZMod N, dft N x k * starRingEnd ℂ (dft N (fnoProj N K y) k) :=
        Finset.sum_congr rfl fun k _ => by rw [hdft_P, hdft_P]; split_ifs <;> simp
      exact mul_left_cancel₀ hNC (h1.symm.trans (heq.trans h2))
    have hdft_sub : ∀ k, dft N (fun n => x n - fnoProj N K x n) k =
        if k ∉ K then dft N x k else 0 := by
      intro k
      have hlin : dft N (fun n => x n - fnoProj N K x n) k =
          dft N x k - dft N (fnoProj N K x) k := by
        unfold dft; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [hlin, hdft_P]; split_ifs <;> simp
    have hres : ∑ n : ZMod N, ‖x n - fnoProj N K x n‖ ^ 2 =
        (1 / (N : ℝ)) * ∑ k ∈ Finset.univ.filter (· ∉ K), ‖dft N x k‖ ^ 2 := by
      have hp := dft_parseval_sq N (fun n => x n - fnoProj N K x n)
      have hl : ∑ k : ZMod N, ‖dft N (fun n => x n - fnoProj N K x n) k‖ ^ 2 =
          ∑ k ∈ Finset.univ.filter (· ∉ K), ‖dft N x k‖ ^ 2 := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ => by rw [hdft_sub]; split_ifs <;> simp
      rw [hl] at hp
      field_simp [ne_of_gt hNpos]; linarith
    have hpyth : ∑ n : ZMod N, ‖x n‖ ^ 2 =
        ∑ n : ZMod N, ‖fnoProj N K x n‖ ^ 2 + ∑ n : ZMod N, ‖x n - fnoProj N K x n‖ ^ 2 := by
      have hx := dft_parseval_sq N x
      have hP := dft_parseval_sq N (fnoProj N K x)
      have hR := dft_parseval_sq N (fun n => x n - fnoProj N K x n)
      have hsplit : ∑ k : ZMod N, ‖dft N x k‖ ^ 2 =
          ∑ k : ZMod N, ‖dft N (fnoProj N K x) k‖ ^ 2 +
          ∑ k : ZMod N, ‖dft N (fun n => x n - fnoProj N K x n) k‖ ^ 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by
          rw [hdft_P, hdft_sub]; by_cases hk : k ∈ K <;> simp [hk]
      nlinarith
    exact ⟨hidem, hself, hres, hpyth⟩
  -- 5. NeRF shift-invariant kernel
  · intro m b x y
    constructor
    · unfold nerfDot nerfEnc
      exact Finset.sum_congr rfl fun j _ => by
        rw [show b j * (x - y) = b j * x - b j * y by ring, Real.cos_sub]
    · unfold nerfDot nerfEnc
      have h1 : ∀ j : Fin m, Real.cos (b j * x) * Real.cos (b j * x) +
          Real.sin (b j * x) * Real.sin (b j * x) = 1 := fun j => by
        linarith [Real.sin_sq_add_cos_sq (b j * x)]
      simp_rw [h1]; simp

/-! ### 4. Haar Orthogonal Wavelet Multiresolution, U-Net Skip Separation & Witnesses -/

/-- 1-level Haar coarse scaling coefficients `c_k = (x_{2k} + x_{2k+1}) / √2`. -/
noncomputable def haarCoarse (M : ℕ) (x : Fin (2 * M) → ℝ) (k : Fin M) : ℝ :=
  (x ⟨2 * k.val, by omega⟩ + x ⟨2 * k.val + 1, by omega⟩) / Real.sqrt 2

/-- 1-level Haar detail wavelet coefficients `d_k = (x_{2k} - x_{2k+1}) / √2`. -/
noncomputable def haarDetail (M : ℕ) (x : Fin (2 * M) → ℝ) (k : Fin M) : ℝ :=
  (x ⟨2 * k.val, by omega⟩ - x ⟨2 * k.val + 1, by omega⟩) / Real.sqrt 2

/-- 1-level Haar synthesis from coarse `c` and detail `d`. -/
noncomputable def haarSynth (M : ℕ) (c d : Fin M → ℝ) (i : Fin (2 * M)) : ℝ :=
  let k : Fin M := ⟨i.val / 2, by omega⟩
  if i.val % 2 = 0 then (c k + d k) / Real.sqrt 2 else (c k - d k) / Real.sqrt 2

/-- Exact recursive energy conservation of an `L`-level dyadic Haar pyramid on `Fin (2^L) → ℝ`. -/
noncomputable def haarPyramidDetailEnergy : ∀ (L : ℕ), (Fin (2 ^ L) → ℝ) → ℝ
  | 0, _ => 0
  | L + 1, x =>
    let x' : Fin (2 * 2 ^ L) → ℝ := fun i => x ⟨i.val, by rw [pow_succ']; exact i.isLt⟩
    (∑ k : Fin (2 ^ L), (haarDetail (2 ^ L) x' k) ^ 2) +
      haarPyramidDetailEnergy L (haarCoarse (2 ^ L) x')

/-- Root scaling coefficient of an `L`-level dyadic Haar pyramid. -/
noncomputable def haarPyramidRoot : ∀ (L : ℕ), (Fin (2 ^ L) → ℝ) → ℝ
  | 0, x => x ⟨0, by simp⟩
  | L + 1, x =>
    let x' : Fin (2 * 2 ^ L) → ℝ := fun i => x ⟨i.val, by rw [pow_succ']; exact i.isLt⟩
    haarPyramidRoot L (haarCoarse (2 ^ L) x')

lemma haar_energy_one (M : ℕ) (x : Fin (2 * M) → ℝ) :
    (∑ k : Fin M, ((haarCoarse M x k) ^ 2 + (haarDetail M x k) ^ 2)) =
      ∑ i : Fin (2 * M), (x i) ^ 2 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlhs : ∀ k : Fin M, (haarCoarse M x k) ^ 2 + (haarDetail M x k) ^ 2 =
      (x ⟨2 * k.val, by omega⟩) ^ 2 + (x ⟨2 * k.val + 1, by omega⟩) ^ 2 := by
    intro k; unfold haarCoarse haarDetail
    rw [div_pow, div_pow, hsq2]; ring
  simp_rw [hlhs]
  have hpair : ∑ i : Fin (2 * M), (x i) ^ 2 =
      ∑ p : Fin M × Fin 2, (x ⟨2 * p.1.val + p.2.val, by omega⟩) ^ 2 := by
    symm
    refine Fintype.sum_equiv
      { toFun := fun p : Fin M × Fin 2 => ⟨2 * p.1.val + p.2.val, by omega⟩
        invFun := fun i : Fin (2 * M) => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
        left_inv := fun ⟨k, b⟩ => by
          apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
        right_inv := fun i => by apply Fin.ext; dsimp only; omega }
      _ _ fun _ => rfl
  rw [hpair, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => by rw [Fin.sum_univ_two]; simp

lemma haar_pyramid_energy : ∀ (L : ℕ) (x : Fin (2 ^ L) → ℝ),
    (haarPyramidRoot L x) ^ 2 + haarPyramidDetailEnergy L x =
      ∑ i : Fin (2 ^ L), (x i) ^ 2 := by
  intro L
  induction L with
  | zero =>
    intro x
    simp [haarPyramidRoot, haarPyramidDetailEnergy]
  | succ L ih =>
    intro x
    let x' : Fin (2 * 2 ^ L) → ℝ := fun i => x ⟨i.val, by rw [pow_succ']; exact i.isLt⟩
    have hrec := ih (haarCoarse (2 ^ L) x')
    have h1 := haar_energy_one (2 ^ L) x'
    have hrew : ∑ i : Fin (2 * 2 ^ L), (x' i) ^ 2 = ∑ i : Fin (2 ^ (L + 1)), (x i) ^ 2 :=
      Fintype.sum_equiv (finCongr (pow_succ' 2 L).symm) _ _ fun _ => rfl
    change (haarPyramidRoot L (haarCoarse (2 ^ L) x')) ^ 2 +
      ((∑ k : Fin (2 ^ L), (haarDetail (2 ^ L) x' k) ^ 2) +
        haarPyramidDetailEnergy L (haarCoarse (2 ^ L) x')) = _
    rw [Finset.sum_add_distrib] at h1
    linarith

set_option maxHeartbeats 400000 in
/-- **Theorem 4 (`haar_mra_orthogonal_unet_and_a49_witness`)**:
1. Exact 1-level Haar MRA (`haarSynth (haarCoarse x) (haarDetail x) = x`, exact energy conservation,
   exact detail-discard bottleneck error `‖x - haarSynth c 0‖₂² = ‖d‖₂²`, and 100% erasure of
   alternating high-frequency mode `(-1)^i`).
2. Exact `L`-level dyadic Haar pyramid energy conservation: `c_root² + ∑_{ℓ < L} ‖d_ℓ‖₂² = ‖x‖₂²`.
3. Concrete witnesses:
   - `N = 6` Dirac comb (`m = 2, d = 3`): exact Donoho–Stark tightness `2 · 3 = 6`.
   - `N = 4, s = 2` aliasing collision (`k = 1` vs `k = 3`): identical on even grid, `‖u - v‖₂² = 8`.
   - `N = 4` averaging filter `(1/2, 1/2, 0, 0)`: `‖ĥ_0‖ = 1` (DC pass), `ĥ_2 = 0` (checkerboard kill).
   - `2`-level (`N = 4`) Haar pyramid on `(1, -1, 3, 1)`: energy `12 = 4 + 8`, root² `= 4`. -/
theorem haar_mra_orthogonal_unet_and_a49_witness :
    (∀ (M : ℕ) (x : Fin (2 * M) → ℝ),
      haarSynth M (haarCoarse M x) (haarDetail M x) = x ∧
      (∑ k : Fin M, ((haarCoarse M x k) ^ 2 + (haarDetail M x k) ^ 2)) =
        ∑ i : Fin (2 * M), (x i) ^ 2 ∧
      (∑ i : Fin (2 * M), (x i - haarSynth M (haarCoarse M x) 0 i) ^ 2) =
        ∑ k : Fin M, (haarDetail M x k) ^ 2) ∧
    (∀ (M : ℕ),
      let alt : Fin (2 * M) → ℝ := fun i => if i.val % 2 = 0 then 1 else -1
      haarCoarse M alt = 0 ∧
      haarSynth M (haarCoarse M alt) 0 = 0 ∧
      ∑ i : Fin (2 * M), (alt i - haarSynth M (haarCoarse M alt) 0 i) ^ 2 = (2 * M : ℝ)) ∧
    (∀ (L : ℕ) (x : Fin (2 ^ L) → ℝ),
      (haarPyramidRoot L x) ^ 2 + haarPyramidDetailEnergy L x =
        ∑ i : Fin (2 ^ L), (x i) ^ 2) ∧
    (zSuppCard (diracComb 6 3) = 2 ∧
     zSuppCard (dft 6 (diracComb 6 3)) = 3 ∧
     zSuppCard (diracComb 6 3) * zSuppCard (dft 6 (diracComb 6 3)) = 6) ∧
    (let u : ZMod 4 → ℂ := fun n => eChar 4 (((1 : ZMod 2).val : ZMod 4) * n)
     let v : ZMod 4 → ℂ := fun n => eChar 4 ((((1 : ZMod 2).val + 2 : ℕ) : ZMod 4) * n)
     subSample 4 2 2 u = subSample 4 2 2 v ∧
     ∑ n : ZMod 4, ‖u n - v n‖ ^ 2 = 8) ∧
    (let h : ZMod 4 → ℂ := fun n => if n = 0 ∨ n = 1 then (1 / 2 : ℂ) else 0
     dft 4 h 0 = 1 ∧ dft 4 h 2 = 0) ∧
    (let x : Fin (2 ^ 2) → ℝ := fun i =>
       match i.val with | 0 => 1 | 1 => -1 | 2 => 3 | _ => 1
     (haarPyramidRoot 2 x) ^ 2 = 4 ∧
     haarPyramidDetailEnergy 2 x = 8 ∧
     ∑ i : Fin (2 ^ 2), (x i) ^ 2 = 12) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsynth : ∀ (M : ℕ) (x : Fin (2 * M) → ℝ),
      haarSynth M (haarCoarse M x) (haarDetail M x) = x := by
    intro M x; funext i
    unfold haarSynth haarCoarse haarDetail
    by_cases he : i.val % 2 = 0
    · rw [if_pos he]
      have hidx : (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * M)) = i := Fin.ext (by dsimp only; omega)
      rw [hidx]; field_simp [hsq2_ne]; rw [hsq2]; ring
    · rw [if_neg he]
      have hidx : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * M)) = i := Fin.ext (by dsimp only; omega)
      rw [hidx]; field_simp [hsq2_ne]; rw [hsq2]; ring
  refine ⟨?_, ?_, haar_pyramid_energy, ?_, ?_, ?_, ?_⟩
  · intro M x
    refine ⟨hsynth M x, haar_energy_one M x, ?_⟩
    have herr : ∀ i : Fin (2 * M),
        x i - haarSynth M (haarCoarse M x) 0 i =
          haarSynth M 0 (haarDetail M x) i := by
      intro i
      have hi := congr_fun (hsynth M x) i
      rw [← hi]
      unfold haarSynth
      split_ifs <;> simp <;> ring
    simp_rw [herr]
    have hres : ∀ i : Fin (2 * M),
        (haarSynth M 0 (haarDetail M x) i) ^ 2 =
          (haarDetail M x ⟨i.val / 2, by omega⟩) ^ 2 / 2 := by
      intro i; unfold haarSynth
      split_ifs <;> simp [div_pow, hsq2]
    simp_rw [hres]
    have hpair : ∑ i : Fin (2 * M), (haarDetail M x ⟨i.val / 2, by omega⟩) ^ 2 / 2 =
        ∑ k : Fin M, ((haarDetail M x k) ^ 2 / 2 + (haarDetail M x k) ^ 2 / 2) := by
      let e : Fin M × Fin 2 ≃ Fin (2 * M) :=
        { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
          invFun := fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
          left_inv := fun ⟨k, b⟩ => by apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
          right_inv := fun i => by apply Fin.ext; dsimp only; omega }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.sum_univ_two]
      have he0 : (e (k, 0)).val = 2 * k.val := by simp [e]
      have he1 : (e (k, 1)).val = 2 * k.val + 1 := by simp [e]
      have h0 : (⟨(e (k, 0)).val / 2, by rw [he0]; omega⟩ : Fin M) = k := Fin.ext (by dsimp only; rw [he0]; omega)
      have h1 : (⟨(e (k, 1)).val / 2, by rw [he1]; omega⟩ : Fin M) = k := Fin.ext (by dsimp only; rw [he1]; omega)
      rw [h0, h1]
    rw [hpair]
    exact Finset.sum_congr rfl fun k _ => by ring
  · intro M alt
    have hc0 : haarCoarse M alt = 0 := by
      funext k; unfold haarCoarse; dsimp only [alt]
      have h0 : (2 * k.val) % 2 = 0 := by omega
      simp [h0]
    have hs0 : haarSynth M (haarCoarse M alt) 0 = 0 := by
      rw [hc0]; funext i; unfold haarSynth; split_ifs <;> simp
    refine ⟨hc0, hs0, ?_⟩
    rw [hs0]
    have h1 : ∀ i : Fin (2 * M), (alt i - (0 : Fin (2 * M) → ℝ) i) ^ 2 = 1 := fun i => by
      dsimp only [alt, Pi.zero_apply]; split_ifs <;> norm_num
    simp_rw [h1]; simp
  · exact (donoho_stark_uncertainty_and_tightness (N := 6)).2 2 3 (by norm_num) (by norm_num) (by norm_num)
  · have halias := (nyquist_aliasing_folding_and_fno_truncation.2.2.1 (N := 4) (s := 2) (M := 2)
      (by norm_num) (by norm_num) (1 : ZMod 2))
    refine ⟨halias.1, ?_⟩
    have h2 := halias.2.2
    dsimp only at h2
    have hcast : (2 : ℝ) * (4 : ℕ) = 8 := by norm_num
    exact h2.trans hcast
  · intro h
    constructor
    · unfold dft
      have : ∀ n : ZMod 4, eChar 4 (-(0 * n)) = 1 := fun n => by simp [eChar_zero]
      simp_rw [this, mul_one]
      have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
      rw [huniv]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 2 by decide,
        show (0 : ZMod 4) ≠ 3 by decide, show (1 : ZMod 4) ≠ 2 by decide,
        show (1 : ZMod 4) ≠ 3 by decide, show (2 : ZMod 4) ≠ 3 by decide,
        or_self, not_false_eq_true]
      have h2n : ¬((2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 1) := by decide
      have h3n : ¬((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 1) := by decide
      dsimp only [h]; simp only [true_or, or_true, h2n, h3n, ↓reduceIte]; norm_num
    · unfold dft
      have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
      rw [huniv]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 2 by decide,
        show (0 : ZMod 4) ≠ 3 by decide, show (1 : ZMod 4) ≠ 2 by decide,
        show (1 : ZMod 4) ≠ 3 by decide, show (2 : ZMod 4) ≠ 3 by decide,
        or_self, not_false_eq_true]
      have h0 : eChar 4 (-(2 * 0 : ZMod 4)) = 1 := by simp [eChar_zero]
      have h1 : eChar 4 (-(2 * 1 : ZMod 4)) = -1 := by
        have hv : (-(2 * 1 : ZMod 4)).val = 2 := by decide
        unfold eChar; rw [hv]
        have : 2 * ↑Real.pi * I * ((2 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) = ↑Real.pi * I := by
          push_cast; ring
        rw [this, Complex.exp_pi_mul_I]
      have h2n : ¬((2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 1) := by decide
      have h3n : ¬((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 1) := by decide
      dsimp only [h]
      simp only [true_or, or_true, h2n, h3n, ↓reduceIte,
        show (-(2 * 0 : ZMod 4)) = 0 by decide, show (-(2 * 1 : ZMod 4)) = -2 by decide] at h0 h1 ⊢
      rw [h0, h1]; norm_num
  · intro x
    have hsum : ∑ i : Fin (2 ^ 2), (x i) ^ 2 = 12 := by
      change ∑ i : Fin 4, (x i) ^ 2 = 12
      rw [Fin.sum_univ_four]; norm_num [x]
    have hroot : haarPyramidRoot 2 x = 2 := by
      dsimp only [haarPyramidRoot, haarCoarse]
      change (((x ⟨0, by decide⟩ + x ⟨1, by decide⟩) / Real.sqrt 2) +
          ((x ⟨2, by decide⟩ + x ⟨3, by decide⟩) / Real.sqrt 2)) / Real.sqrt 2 = 2
      dsimp only [x]
      field_simp [hsq2_ne]; rw [hsq2]; norm_num
    have hdet : haarPyramidDetailEnergy 2 x = 8 := by
      have he := haar_pyramid_energy 2 x
      rw [hroot, hsum] at he; linarith
    exact ⟨by rw [hroot]; norm_num, hdet, hsum⟩

end TheoryLab.NNSubRiemannian.A49
