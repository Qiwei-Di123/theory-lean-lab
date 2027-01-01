import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M32SpectralEmergenceAndOverhead

/-!
# M42 (`M-4` | `M32 × M04`):
# `d`-Dimensional Periodic Sobolev/Matérn Scaling (`(2s - d)/(2α)` Curse of Dimensionality),
# Exact Chinchilla Optimal `(N, D)` Compute-Allocation Frontier,
# and Exact Discrete 1D Heaviside / ReLU Neural-Net NTK Spectral Emergence (`a = 2`, `D² R = I`)

Advances `FRAMEWORK.md` **`M-4`** beyond `M32`'s 1D spectral emergence and systems overhead:

1. **Multi-Dimensional `d`-D Torus Sobolev/Matérn Scaling & Curse of Dimensionality**:
   - `torusLapEig N k = ∑ j : Fin d, 4 sin²(π k_j / N)` with exact two-sided Jordan sandwich
     `16 ‖k‖₂² / N² ≤ torusLapEig N k ≤ 4 π² ‖k‖₂² / N²`.
   - `shell_card_bounds`: Positive-orthant shell-ordered lattice enumeration `Q_d(R)` satisfies
     `r^d ≤ m ≤ (r + 1)^d` (`⇒ (1/2) m^{1/d} ≤ r ≤ m^{1/d}`), **proved constructively** for all
     `d ≥ 1, R ≥ 1` via cardinality of `Q_d(r) = {k | max_j k_j ≤ r} \ {0}` (`= (r + 1)^d - 1`)!
   - `multidim_torus_matern_emergent_scaling`: Bridges directly into `M32.spectral_transfer_to_m04`
     to derive the **exact `d`-D Neural Scaling Law `L_d(t) = Θ(t^{-(2s - d) / (2α)})`** for all
     `s > d / 2, α > 0`, plus `curse_of_dim_exponent_drop` (`d₁ < d₂ ⇒ γ(d₂) < γ(d₁)`).

2. **Exact Chinchilla Optimal `(N, D)` Compute-Allocation Frontier (Hoffmann et al. 2022)**:
   - `chinchilla_optimal_allocation_exact`: Exact unique global minimizer `(N*(C), D*(C))` of
     `E + A N^{-α} + B D^{-β}` subject to `6 N D = C` via strict weighted AM-GM
     (`Real.geom_mean_le_arith_mean2_weighted` with weights `β/(α+β)` and `α/(α+β)`),
     exact Pareto balance `α A N*^{-α} = β B D*^{-β}`, and exact exponent **`-(αβ)/(α+β)`**.
   - `chinchilla_suboptimal_exponent_gap`: Every Kaplan-style unbalanced allocation `N ∝ C^p, D ∝ C^{1-p}`
     (`0 < p < 1, p ≠ β/(α+β)`) strictly loses exponent `min(α p, β (1 - p)) < α β / (α + β)`.

3. **Exact Discrete 1D Heaviside & ReLU Neural-Network NTK Spectral Emergence**:
   - `heavisideMat N` (`1_{j ≤ i}`), `reluMat N` (`max(i - j + 1, 0)`), and `diffMat N` (backward difference):
     * `heaviside_ntk_eq_min`: `H Hᵀ = (fun i j => min i j + 1)` (exact Brownian-motion / Heaviside NTK);
     * `diffMat_mul_heavisideMat`: `D H = I_N`;
     * `diffMat_mul_reluMat`: `D R = H` and `diffMat_sq_mul_reluMat`: `D² R = I_N` (exact 4th-order inverse
       `K_ReLU * ((D²)ᵀ D²) = I_N`!);
     * `heaviside_ntk_exact_eig`: For all `N ≥ 1, k : Fin N`, `v_k(j) = sin((j + 1)(2k + 1)π / (2N + 1))`
       is an **exact eigenvector** of `H Hᵀ` with eigenvalue `(4 sin²((2k+1)π / (2(2N+1))))⁻¹`;
     * `heaviside_ntk_emergent_scaling`: Modewise `1/(4 π²) m^{-2} ≤ λ̃_m ≤ m^{-2}` bridged straight into
       `M32.spectral_transfer_to_m04` yielding the **exact `a = 2` Heaviside-NTK scaling law `Θ(t^{-(b-1)/2})`**!

4. **Concrete Witness (`m42_multidim_chinchilla_relu_ntk_witness`)**:
   - `d = 1, 2, 3` (`s = 2, α = 1`): exact exponent drop `3/2 > 1 > 1/2`;
   - Chinchilla `A = B = 1, α = β = 1, C = 24`: unique optimal `N* = D* = 2`, `L* - E = 1` vs. `(4, 1) → 5/4 > 1`;
   - Discrete `N = 3` Heaviside/ReLU NTK matrix identities (`(H Hᵀ) 1 2 = 2`, `D² R = I₃`, `K_ReLU⁻¹ = (D²)ᵀ D²`).
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian.M32

namespace TheoryLab.NNSubRiemannian.M42ScalingAndNTK

/-! ### Part 1: Multi-Dimensional `d`-D Periodic Sobolev/Matérn Scaling & Curse of Dimensionality -/

/-- Exact discrete `d`-dimensional periodic torus Laplacian eigenvalue `∑_j 4 sin²(π k_j / N)`. -/
noncomputable def torusLapEig {d : ℕ} (N : ℕ) (k : Fin d → ℕ) : ℝ :=
  ∑ j : Fin d, 4 * Real.sin (Real.pi * (k j : ℝ) / (N : ℝ)) ^ 2

/-- Jordan two-sided bound on the `d`-D discrete torus Laplacian eigenvalue (`∀ j, k j ≤ N / 2`). -/
lemma torusLapEig_two_sided {d N : ℕ} (hN : 2 ≤ N) {k : Fin d → ℕ}
    (hk : ∀ j : Fin d, k j ≤ N / 2) :
    16 * (∑ j : Fin d, ((k j : ℝ) ^ 2)) / (N : ℝ) ^ 2 ≤ torusLapEig N k ∧
    torusLapEig N k ≤ 4 * Real.pi ^ 2 * (∑ j : Fin d, ((k j : ℝ) ^ 2)) / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcoord : ∀ j : Fin d,
      16 * (k j : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ 4 * Real.sin (Real.pi * (k j : ℝ) / (N : ℝ)) ^ 2 ∧
      4 * Real.sin (Real.pi * (k j : ℝ) / (N : ℝ)) ^ 2 ≤ 4 * Real.pi ^ 2 * (k j : ℝ) ^ 2 / (N : ℝ) ^ 2 :=
    fun j => by
      set u : ℝ := Real.pi * (k j : ℝ) / (N : ℝ)
      have hu0 : 0 ≤ u := by dsimp only [u]; positivity
      have hk_le : (k j : ℝ) ≤ (N : ℝ) / 2 := by
        have h1 : 2 * k j ≤ N := by have := hk j; omega
        have h2 : (2 : ℝ) * (k j : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
        linarith
      have hu_hi : u ≤ Real.pi / 2 := by
        dsimp only [u]; rw [div_le_iff₀ hNpos]; nlinarith
      have hlo : 2 / Real.pi * u ≤ Real.sin u := Real.mul_le_sin hu0 hu_hi
      have hhi : Real.sin u ≤ u := Real.sin_le hu0
      have hlo_eq : 2 / Real.pi * u = 2 * (k j : ℝ) / (N : ℝ) := by
        dsimp only [u]; field_simp [hpi.ne', hNpos.ne']
      rw [hlo_eq] at hlo
      have hs_lo : (2 * (k j : ℝ) / (N : ℝ)) ^ 2 ≤ Real.sin u ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlo 2
      have hs_hi : Real.sin u ^ 2 ≤ u ^ 2 :=
        pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith)) hhi 2
      constructor
      · calc 16 * (k j : ℝ) ^ 2 / (N : ℝ) ^ 2 = 4 * (2 * (k j : ℝ) / (N : ℝ)) ^ 2 := by ring
          _ ≤ 4 * Real.sin u ^ 2 := by nlinarith
      · calc 4 * Real.sin u ^ 2 ≤ 4 * u ^ 2 := by nlinarith
          _ = 4 * Real.pi ^ 2 * (k j : ℝ) ^ 2 / (N : ℝ) ^ 2 := by dsimp only [u]; ring
  constructor
  · unfold torusLapEig
    calc 16 * (∑ j : Fin d, (k j : ℝ) ^ 2) / (N : ℝ) ^ 2
        = ∑ j : Fin d, 16 * (k j : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_div]
      _ ≤ ∑ j : Fin d, 4 * Real.sin (Real.pi * (k j : ℝ) / (N : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun j _ => (hcoord j).1
  · unfold torusLapEig
    calc ∑ j : Fin d, 4 * Real.sin (Real.pi * (k j : ℝ) / (N : ℝ)) ^ 2
        ≤ ∑ j : Fin d, 4 * Real.pi ^ 2 * (k j : ℝ) ^ 2 / (N : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ => (hcoord j).2
      _ = 4 * Real.pi ^ 2 * (∑ j : Fin d, (k j : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_div]

/-- `ℓ_∞` shell radius of a multi-index `k : Fin d → ℕ`. -/
def shellRad {d : ℕ} (hd : 0 < d) (k : Fin d → ℕ) : ℕ :=
  (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ k

/-- Nonzero positive-orthant lattice cube `Q_d(R) = {k : Fin d → ℕ | 1 ≤ shellRad k ≤ R}`. -/
def posCube {d : ℕ} (hd : 0 < d) (R : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (R + 1)).filter fun k => 1 ≤ shellRad hd k

/-- Exact cardinality `|Q_d(R)| = (R + 1)^d - 1`. -/
lemma card_posCube {d : ℕ} (hd : 0 < d) (R : ℕ) :
    (posCube hd R).card = (R + 1) ^ d - 1 := by
  let box : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d => Finset.range (R + 1)
  have hzero_mem : (0 : Fin d → ℕ) ∈ box := by simp [box]
  have heq : posCube hd R = box.erase 0 := by
    ext k; simp only [posCube, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hkb, hpos⟩
      refine ⟨fun h0 => ?_, hkb⟩
      subst h0
      have : shellRad hd (0 : Fin d → ℕ) = 0 := by
        unfold shellRad
        exact le_antisymm (Finset.sup'_le _ _ fun _ _ => le_rfl) (Nat.zero_le _)
      omega
    · rintro ⟨hne, hkb⟩
      refine ⟨hkb, ?_⟩
      by_contra h0; push_neg at h0
      have hall : ∀ j : Fin d, k j = 0 := fun j => by
        have := Finset.le_sup' (f := k) (Finset.mem_univ j)
        change k j ≤ shellRad hd k at this; omega
      exact hne (funext hall)
  rw [heq, Finset.card_erase_of_mem hzero_mem]
  have hcard : box.card = (R + 1) ^ d := by
    simp [box, Fintype.card_fin]
  rw [hcard]

/-- **Constructive Shell-Ordered Enumeration of `Q_d(R)`**:
There exists a bijection `e : Fin ((R+1)^d - 1) ≃ Q_d(R)` whose 1-based index `m = idx + 1`
satisfies exact shell bounds **`(shellRad (e idx))^d ≤ m ≤ (shellRad (e idx) + 1)^d - 1`**! -/
theorem exists_shell_ordered_enum {d : ℕ} (hd : 0 < d) (R : ℕ) :
    ∃ e : Fin ((R + 1) ^ d - 1) ≃ posCube hd R,
      ∀ i : Fin ((R + 1) ^ d - 1),
        let r := shellRad hd (e i).val
        r ^ d ≤ i.val + 1 ∧ i.val + 1 ≤ (r + 1) ^ d - 1 := by
  let S : Finset (Fin d → ℕ) := posCube hd R
  let shellOf : ℕ → Finset (Fin d → ℕ) := fun r => S.filter fun k => shellRad hd k = r
  have hmem_shell : ∀ r x, x ∈ (shellOf r).toList ↔ x ∈ S ∧ shellRad hd x = r := fun r x => by
    simp [shellOf]
  let L : List (Fin d → ℕ) := (List.range R).flatMap (fun i => (shellOf (i + 1)).toList)
  have hmem_S : ∀ x, x ∈ L ↔ x ∈ S := fun x => by
    simp only [L, List.mem_flatMap, List.mem_range, hmem_shell]
    constructor
    · rintro ⟨_, _, hx, _⟩; exact hx
    · intro hx
      have hr1 : 1 ≤ shellRad hd x := (Finset.mem_filter.mp hx).2
      have hrR : shellRad hd x ≤ R := Finset.sup'_le _ _ fun j _ =>
        Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 j))
      exact ⟨shellRad hd x - 1, by omega, hx, by omega⟩
  have hnodup : L.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i _ => (shellOf (i + 1)).nodup_toList, ?_⟩
    refine List.Pairwise.imp_of_mem (fun {i j} _ _ hne => ?_) (List.nodup_range (n := R))
    intro x hx1 hx2
    have e1 := ((hmem_shell (i + 1) x).mp hx1).2
    have e2 := ((hmem_shell (j + 1) x).mp hx2).2
    omega
  have hsorted : L.Pairwise (fun a b => shellRad hd a ≤ shellRad hd b) := by
    refine List.pairwise_flatMap.mpr ⟨fun i _ => List.pairwise_iff_get.mpr fun a b _ => ?_, ?_⟩
    · have ea := ((hmem_shell (i + 1) _).mp (List.get_mem _ a)).2
      have eb := ((hmem_shell (i + 1) _).mp (List.get_mem _ b)).2
      omega
    · refine List.Pairwise.imp (fun {i j} hij => ?_) List.pairwise_lt_range
      intro a ha b hb
      have ea := ((hmem_shell (i + 1) a).mp ha).2
      have eb := ((hmem_shell (j + 1) b).mp hb).2
      omega
  have hlen : L.length = (R + 1) ^ d - 1 := by
    have hcard_eq : L.toFinset = S := by
      ext x; rw [List.mem_toFinset, hmem_S]
    rw [← List.toFinset_card_of_nodup hnodup, hcard_eq, card_posCube hd R]
  let f : Fin ((R + 1) ^ d - 1) → posCube hd R := fun i =>
    ⟨L.get ⟨i.val, by omega⟩, (hmem_S _).mp (List.get_mem L _)⟩
  have hfinj : Function.Injective f := fun i j hij => by
    have hval : L.get ⟨i.val, by omega⟩ = L.get ⟨j.val, by omega⟩ := congr_arg Subtype.val hij
    have := (List.nodup_iff_injective_get.mp hnodup) hval
    exact Fin.ext (Fin.mk.inj this)
  have hfcard : Fintype.card (Fin ((R + 1) ^ d - 1)) = Fintype.card (posCube hd R) := by
    simp [card_posCube hd R]
  let e : Fin ((R + 1) ^ d - 1) ≃ posCube hd R :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hfcard⟩)
  refine ⟨e, fun i => ?_⟩
  intro r
  have hr_pos : 1 ≤ r := (Finset.mem_filter.mp (e i).property).2
  have hr_le : r ≤ R := by
    have hkb := (Finset.mem_filter.mp (e i).property).1
    unfold r shellRad
    exact Finset.sup'_le _ _ fun j _ => by
      have hj := Fintype.mem_piFinset.mp hkb j
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hmono : ∀ a b : Fin ((R + 1) ^ d - 1), a.val < b.val →
      shellRad hd (e a).val ≤ shellRad hd (e b).val := fun a b hab =>
    List.pairwise_iff_get.mp hsorted ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
  -- Lower bound: `posCube hd (r - 1) ⊆ image of {a | a.val < i.val}`
  have hlo : (posCube hd (r - 1)).card ≤ i.val := by
    have hsub : posCube hd (r - 1) ⊆
        (Finset.univ.filter fun a : Fin ((R + 1) ^ d - 1) => a.val < i.val).image (fun a => (e a).val) :=
      fun k hk => by
        have hkr_le : shellRad hd k ≤ r - 1 := by
          have hkb := (Finset.mem_filter.mp hk).1
          unfold shellRad
          exact Finset.sup'_le _ _ fun j _ =>
            Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp hkb j))
        have hk_mem : k ∈ posCube hd R := by
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_,
            (Finset.mem_filter.mp hk).2⟩
          have := Finset.le_sup' (f := k) (Finset.mem_univ j)
          change k j ≤ shellRad hd k at this; omega
        let a := e.symm ⟨k, hk_mem⟩
        have ha_val : (e a).val = k := congr_arg Subtype.val (e.apply_symm_apply ⟨k, hk_mem⟩)
        refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ha_val⟩
        by_contra hge; push_neg at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · have : k = (e i).val := by rw [← ha_val]; congr 2; exact Fin.ext heq.symm
          have : shellRad hd k = r := congr_arg (shellRad hd) this
          omega
        · have := hmono i a hlt; rw [ha_val] at this; omega
    calc (posCube hd (r - 1)).card
        ≤ ((Finset.univ.filter fun a : Fin ((R + 1) ^ d - 1) => a.val < i.val).image
            (fun a => (e a).val)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun a : Fin ((R + 1) ^ d - 1) => a.val < i.val).card :=
          Finset.card_image_le
      _ = i.val := by
          have : (Finset.univ.filter fun a : Fin ((R + 1) ^ d - 1) => a.val < i.val).card =
              (Finset.range i.val).card :=
            Finset.card_bij (fun a _ => a.val)
              (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
              (fun _ _ _ _ h => Fin.ext h)
              (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) i.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
          simpa using this
  -- Upper bound: `image of {a | a.val ≤ i.val} ⊆ posCube hd r`
  have hhi : i.val + 1 ≤ (posCube hd r).card := by
    have hsub : (Finset.univ.filter fun a : Fin ((R + 1) ^ d - 1) => a.val ≤ i.val).image
        (fun a => (e a).val) ⊆ posCube hd r := fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨a, ha, rfl⟩
      have hle : a.val ≤ i.val := (Finset.mem_filter.mp ha).2
      have hrad : shellRad hd (e a).val ≤ r := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · have : a = i := Fin.ext heq; rw [this]
        · exact hmono a i hlt
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_,
        (Finset.mem_filter.mp (e a).property).2⟩
      have := Finset.le_sup' (f := (e a).val) (Finset.mem_univ j)
      change (e a).val j ≤ shellRad hd (e a).val at this; omega
    have hinj_e : Function.Injective (fun a : Fin ((R + 1) ^ d - 1) => (e a).val) :=
      fun _ _ h => e.injective (Subtype.ext h)
    have hcard_l : (Finset.univ.filter fun a : Fin ((R + 1) ^ d - 1) => a.val ≤ i.val).card =
        i.val + 1 := by
      have : (Finset.univ.filter fun a : Fin ((R + 1) ^ d - 1) => a.val ≤ i.val).card =
          (Finset.range (i.val + 1)).card :=
        Finset.card_bij (fun a _ => a.val)
          (fun a ha => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2))
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) i.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩, rfl⟩)
      simpa using this
    calc i.val + 1 = (Finset.univ.filter fun a : Fin ((R + 1) ^ d - 1) => a.val ≤ i.val).card := hcard_l.symm
      _ = ((Finset.univ.filter fun a : Fin ((R + 1) ^ d - 1) => a.val ≤ i.val).image
            (fun a => (e a).val)).card := (Finset.card_image_of_injective _ hinj_e).symm
      _ ≤ (posCube hd r).card := Finset.card_le_card hsub
  rw [card_posCube hd (r - 1), show r - 1 + 1 = r by omega] at hlo
  rw [card_posCube hd r] at hhi
  have hrpow : 1 ≤ r ^ d := Nat.one_le_pow d r hr_pos
  exact ⟨by omega, hhi⟩

/-- **First-Principles `d`-Dimensional Torus Sobolev/Matérn Neural Scaling Law (`L_d(t) = Θ(t^{-(2s-d)/(2α)})`)**:
Constructively enumerates `Q_d(R)` (`R ≤ N / 2`) in shell order and feeds the exact modewise
`m^{-2α/d}` and `m^{-2s/d}` bounds straight into `M32.spectral_transfer_to_m04`! -/
theorem multidim_torus_matern_emergent_scaling {d N R : ℕ} {α s : ℝ}
    (hd : 0 < d) (hN : 2 ≤ N) (hR : R ≤ N / 2)
    (hα : 0 < α) (hs : (d : ℝ) / 2 < s) :
    let M : ℕ := (R + 1) ^ d - 1
    let a : ℝ := 2 * α / (d : ℝ)
    let b : ℝ := 2 * s / (d : ℝ)
    let γ : ℝ := (2 * s - (d : ℝ)) / (2 * α)
    ∃ (lam cSq : ℕ → ℝ),
      (∃ e : Fin M ≃ posCube hd R, ∀ i : Fin M,
        lam (i.val + 1) = ((N : ℝ) ^ 2 * torusLapEig N (e i).val) ^ (-α) ∧
        cSq (i.val + 1) = ((N : ℝ) ^ 2 * torusLapEig N (e i).val) ^ (-s)) ∧
      (0 < γ) ∧
      (let p : ℕ := Nat.ceil (b / a)
       let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
       let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
           (1 + 1 / (b - 1))
       let κ_lo : ℝ := (4 * Real.pi ^ 2 * (d : ℝ)) ^ (-α)
       let κ_hi : ℝ := (4 : ℝ) ^ (-α)
       let μ_lo : ℝ := (4 * Real.pi ^ 2 * (d : ℝ)) ^ (-s)
       let μ_hi : ℝ := (4 : ℝ) ^ (-s)
       (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_lo * t →
         generalSpectralLoss lam cSq M t ≤ μ_hi * c_hi * (κ_lo * t) ^ (-γ)) ∧
       (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_hi * t → 2 * Nat.ceil ((κ_hi * t) ^ (1 / a)) ≤ M →
         μ_lo * c_lo * (κ_hi * t) ^ (-γ) ≤ generalSpectralLoss lam cSq M t)) := by
  intro M a b γ
  obtain ⟨e, he⟩ := exists_shell_ordered_enum hd R
  let lam : ℕ → ℝ := fun m =>
    if hm : 1 ≤ m ∧ m ≤ M then
      ((N : ℝ) ^ 2 * torusLapEig N (e ⟨m - 1, by omega⟩).val) ^ (-α)
    else 0
  let cSq : ℕ → ℝ := fun m =>
    if hm : 1 ≤ m ∧ m ≤ M then
      ((N : ℝ) ^ 2 * torusLapEig N (e ⟨m - 1, by omega⟩).val) ^ (-s)
    else 0
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs_pos : 0 < s := by linarith
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hb_gt1 : 1 < b := by
    dsimp only [b]; rw [one_lt_div hd_pos]; linarith
  have hγ_eq : (b - 1) / a = γ := by
    dsimp only [a, b, γ]; field_simp [hd_pos.ne', hα.ne']
  have hnorm_bounds : ∀ (m : ℕ) (hm : m ∈ Finset.Icc 1 M),
      let k := (e ⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩).val
      4 * (m : ℝ) ^ (2 / (d : ℝ)) ≤ (N : ℝ) ^ 2 * torusLapEig N k ∧
      (N : ℝ) ^ 2 * torusLapEig N k ≤ 4 * Real.pi ^ 2 * (d : ℝ) * (m : ℝ) ^ (2 / (d : ℝ)) := by
    intro m hm k
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    let idx : Fin M := ⟨m - 1, by omega⟩
    have hidx_eq : idx.val + 1 = m := by dsimp only [idx]; omega
    have hr := he idx
    dsimp only at hr
    rw [hidx_eq] at hr
    set r := shellRad hd k
    have hr_pos : 1 ≤ r := (Finset.mem_filter.mp (e idx).property).2
    have hkb : ∀ j : Fin d, k j ≤ r := fun j =>
      Finset.le_sup' (f := k) (Finset.mem_univ j)
    have hr_leR : r ≤ R := by
      have hmem := (Finset.mem_filter.mp (e idx).property).1
      unfold r shellRad
      exact Finset.sup'_le _ _ fun j _ =>
        Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp hmem j))
    have htor := torusLapEig_two_sided hN (k := k) (fun j => le_trans (hkb j) (le_trans hr_leR hR))
    have hsq_lo : (r : ℝ) ^ 2 ≤ ∑ j : Fin d, (k j : ℝ) ^ 2 := by
      obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ k
      have hk0 : k j0 = r := hj0.symm
      calc (r : ℝ) ^ 2 = (k j0 : ℝ) ^ 2 := by rw [hk0]
        _ ≤ ∑ j : Fin d, (k j : ℝ) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ j0)
    have hsq_hi : ∑ j : Fin d, (k j : ℝ) ^ 2 ≤ (d : ℝ) * (r : ℝ) ^ 2 := by
      calc ∑ j : Fin d, (k j : ℝ) ^ 2
          ≤ ∑ _j : Fin d, (r : ℝ) ^ 2 := Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hkb j)) 2
        _ = (d : ℝ) * (r : ℝ) ^ 2 := by simp
    have hN2_lo : 16 * (r : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * torusLapEig N k := by
      have h := mul_le_mul_of_nonneg_left htor.1 (sq_nonneg (N : ℝ))
      field_simp [hN_pos.ne'] at h; linarith
    have hN2_hi : (N : ℝ) ^ 2 * torusLapEig N k ≤ 4 * Real.pi ^ 2 * (d : ℝ) * (r : ℝ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left htor.2 (sq_nonneg (N : ℝ))
      field_simp [hN_pos.ne'] at h; nlinarith [Real.pi_pos]
    have hm_le_2r : (m : ℝ) ≤ (2 * (r : ℝ)) ^ d := by
      have h1 : m ≤ (r + 1) ^ d := by omega
      have h2 : (r + 1) ^ d ≤ (2 * r) ^ d := Nat.pow_le_pow_left (by omega) d
      exact_mod_cast le_trans h1 h2
    have hr_ge : (m : ℝ) ^ (1 / (d : ℝ)) / 2 ≤ (r : ℝ) := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_2r (by positivity : 0 ≤ 1 / (d : ℝ))
      have h2 : ((2 * (r : ℝ)) ^ d) ^ (1 / (d : ℝ)) = 2 * (r : ℝ) := by
        rw [← Real.rpow_natCast (2 * (r : ℝ)) d, ← Real.rpow_mul (by positivity)]
        simp [hd_pos.ne']
      rw [h2] at h1; linarith
    have hr_le : (r : ℝ) ≤ (m : ℝ) ^ (1 / (d : ℝ)) := by
      have h1 : (r : ℝ) ^ d ≤ (m : ℝ) := by exact_mod_cast hr.1
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / (d : ℝ))
      have h3 : ((r : ℝ) ^ d) ^ (1 / (d : ℝ)) = (r : ℝ) := by
        rw [← Real.rpow_natCast (r : ℝ) d, ← Real.rpow_mul (Nat.cast_nonneg r)]
        simp [hd_pos.ne']
      rwa [h3] at h2
    have hr2_lo : (m : ℝ) ^ (2 / (d : ℝ)) / 4 ≤ (r : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hr_ge 2
      have hp : ((m : ℝ) ^ (1 / (d : ℝ))) ^ 2 = (m : ℝ) ^ (2 / (d : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg m)]; congr 1; push_cast; ring
      rw [div_pow, hp] at hsq; linarith
    have hr2_hi : (r : ℝ) ^ 2 ≤ (m : ℝ) ^ (2 / (d : ℝ)) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le 2
      have hp : ((m : ℝ) ^ (1 / (d : ℝ))) ^ 2 = (m : ℝ) ^ (2 / (d : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg m)]; congr 1; push_cast; ring
      rwa [hp] at hsq
    have hpi_d : 0 ≤ 4 * Real.pi ^ 2 * (d : ℝ) := by positivity
    exact ⟨by linarith, le_trans hN2_hi (mul_le_mul_of_nonneg_left hr2_hi hpi_d)⟩
  have hpow_sand : ∀ {q : ℝ} (hq : 0 < q) (m : ℕ) (hm : m ∈ Finset.Icc 1 M),
      (4 * Real.pi ^ 2 * (d : ℝ)) ^ (-q) * (m : ℝ) ^ (-(2 * q / (d : ℝ))) ≤
        ((N : ℝ) ^ 2 * torusLapEig N (e ⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩).val) ^ (-q) ∧
      ((N : ℝ) ^ 2 * torusLapEig N (e ⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩).val) ^ (-q) ≤
        (4 : ℝ) ^ (-q) * (m : ℝ) ^ (-(2 * q / (d : ℝ))) := fun {q} hq m hm => by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have ⟨hlo, hhi⟩ := hnorm_bounds m hm
    have hpos1 : 0 < 4 * (m : ℝ) ^ (2 / (d : ℝ)) := by positivity
    have hpos2 : 0 < (N : ℝ) ^ 2 * torusLapEig N (e ⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩).val :=
      lt_of_lt_of_le hpos1 hlo
    constructor
    · have h := Real.rpow_le_rpow_of_nonpos hpos2 hhi (by linarith : -q ≤ 0)
      have heq : (4 * Real.pi ^ 2 * (d : ℝ) * (m : ℝ) ^ (2 / (d : ℝ))) ^ (-q) =
          (4 * Real.pi ^ 2 * (d : ℝ)) ^ (-q) * (m : ℝ) ^ (-(2 * q / (d : ℝ))) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hmp.le]
        congr 2; ring
      rwa [heq] at h
    · have h := Real.rpow_le_rpow_of_nonpos hpos1 hlo (by linarith : -q ≤ 0)
      have heq : (4 * (m : ℝ) ^ (2 / (d : ℝ))) ^ (-q) =
          (4 : ℝ) ^ (-q) * (m : ℝ) ^ (-(2 * q / (d : ℝ))) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hmp.le]
        congr 2; ring
      rwa [heq] at h
  have htr := spectral_transfer_to_m04 (a := a) (b := b)
    (κ_lo := (4 * Real.pi ^ 2 * (d : ℝ)) ^ (-α)) (κ_hi := (4 : ℝ) ^ (-α))
    (μ_lo := (4 * Real.pi ^ 2 * (d : ℝ)) ^ (-s)) (μ_hi := (4 : ℝ) ^ (-s))
    (lam := lam) (cSq := cSq) (M := M)
    ha_pos hb_gt1
    (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by norm_num) _)
    (fun m hm => by
      have hm' := Finset.mem_Icc.mp hm
      simp only [lam, hm', and_self, dite_true]
      exact (hpow_sand hα m hm).1)
    (fun m hm => by
      have hm' := Finset.mem_Icc.mp hm
      simp only [lam, hm', and_self, dite_true]
      exact (hpow_sand hα m hm).2)
    (fun m hm => by
      have hm' := Finset.mem_Icc.mp hm
      simp only [cSq, hm', and_self, dite_true]
      exact (hpow_sand hs_pos m hm).1)
    (fun m hm => by
      have hm' := Finset.mem_Icc.mp hm
      simp only [cSq, hm', and_self, dite_true]
      exact (hpow_sand hs_pos m hm).2)
  rw [hγ_eq] at htr
  refine ⟨lam, cSq, ⟨e, fun i => ?_⟩, by dsimp only [γ]; exact div_pos (by linarith) (by positivity), htr⟩
  have hmem : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ M := ⟨by omega, by omega⟩
  simp only [lam, cSq, hmem, and_self, dite_true, Nat.add_sub_cancel, Fin.eta]
  exact ⟨rfl, rfl⟩

/-- **Curse of Dimensionality**: For fixed smoothness `s` and kernel order `α > 0`, increasing
dimension `d₁ < d₂ < 2s` strictly degrades the neural scaling exponent `(2s - d₂)/(2α) < (2s - d₁)/(2α)`. -/
theorem curse_of_dim_exponent_drop {d1 d2 : ℕ} {α s : ℝ}
    (h12 : d1 < d2) (hα : 0 < α) :
    (2 * s - (d2 : ℝ)) / (2 * α) < (2 * s - (d1 : ℝ)) / (2 * α) := by
  have hd : (d1 : ℝ) < (d2 : ℝ) := Nat.cast_lt.mpr h12
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-! ### Part 2: Exact Chinchilla Optimal `(N, D)` Compute-Allocation Frontier -/

noncomputable def chinchillaLoss (E A B α β N D : ℝ) : ℝ :=
  E + A * N ^ (-α) + B * D ^ (-β)

/-- **Exact Chinchilla Optimal Frontier (Hoffmann et al. 2022)**:
Under compute constraint `6 N D = C`, strict weighted AM-GM proves `(N*(C), D*(C))` is the
**unique** global minimizer, obeys exact Pareto balance `α A N*^{-α} = β B D*^{-β}`, and achieves
the exact scaling law `L*(C) - E = K C^{-αβ/(α+β)}`! -/
theorem chinchilla_optimal_allocation_exact {E A B α β C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C) :
    let Nstar := ((α * A / (β * B)) * (C / 6) ^ β) ^ (1 / (α + β))
    let Dstar := (C / 6) / Nstar
    let Lstar := E + (α + β) * (A / β) ^ (β / (α + β)) * (B / α) ^ (α / (α + β)) *
        (C / 6) ^ (-(α * β / (α + β)))
    0 < Nstar ∧ 0 < Dstar ∧ 6 * Nstar * Dstar = C ∧
    α * A * Nstar ^ (-α) = β * B * Dstar ^ (-β) ∧
    chinchillaLoss E A B α β Nstar Dstar = Lstar ∧
    (∀ N D : ℝ, 0 < N → 0 < D → 6 * N * D = C →
      Lstar ≤ chinchillaLoss E A B α β N D ∧
      (chinchillaLoss E A B α β N D = Lstar ↔ N = Nstar ∧ D = Dstar)) := by
  intro Nstar Dstar Lstar
  have hsum : 0 < α + β := by linarith
  have hC6 : 0 < C / 6 := by linarith
  have hNpos : 0 < Nstar := Real.rpow_pos_of_pos (by positivity) _
  have hDpos : 0 < Dstar := div_pos hC6 hNpos
  have hbudget : 6 * Nstar * Dstar = C := by dsimp only [Dstar]; field_simp [hNpos.ne']
  have hND_star : Nstar * Dstar = C / 6 := by linarith
  have hNpow : Nstar ^ (α + β) = (α * A / (β * B)) * (C / 6) ^ β := by
    dsimp only [Nstar]; rw [← Real.rpow_mul (by positivity)]
    have : 1 / (α + β) * (α + β) = 1 := by field_simp [hsum.ne']
    rw [this, Real.rpow_one]
  have hbal : α * A * Nstar ^ (-α) = β * B * Dstar ^ (-β) := by
    have h1 : Nstar ^ α * Nstar ^ β = (α * A / (β * B)) * (C / 6) ^ β := by
      rw [← Real.rpow_add hNpos]; exact hNpow
    have hDpow : Dstar ^ (-β) = Nstar ^ β / (C / 6) ^ β := by
      dsimp only [Dstar]; rw [Real.rpow_neg hDpos.le, Real.div_rpow hC6.le hNpos.le, inv_div]
    rw [Real.rpow_neg hNpos.le, hDpow]
    have hNpα : 0 < Nstar ^ α := Real.rpow_pos_of_pos hNpos α
    have hCpβ : 0 < (C / 6) ^ β := Real.rpow_pos_of_pos hC6 β
    field_simp [hNpα.ne', hCpβ.ne', hβ.ne', hB.ne'] at h1 ⊢
    nlinarith
  let w1 : ℝ := β / (α + β)
  let w2 : ℝ := α / (α + β)
  have hw1 : 0 < w1 := div_pos hβ hsum
  have hw2 : 0 < w2 := div_pos hα hsum
  have hwsum : w1 + w2 = 1 := by dsimp only [w1, w2]; field_simp [hsum.ne']; ring
  have hgeom : ∀ N D : ℝ, 0 < N → 0 < D → 6 * N * D = C →
      let u := ((α + β) / β) * A * N ^ (-α)
      let v := ((α + β) / α) * B * D ^ (-β)
      u ^ w1 * v ^ w2 = (α + β) * (A / β) ^ w1 * (B / α) ^ w2 *
        (C / 6) ^ (-(α * β / (α + β))) := fun N D hN hD hbud => by
    intro u v
    have hND : N * D = C / 6 := by linarith
    have hu : u ^ w1 = (α + β) ^ w1 * (A / β) ^ w1 * N ^ (-(α * β / (α + β))) := by
      have : u = (α + β) * (A / β) * N ^ (-α) := by dsimp only [u]; ring
      rw [this, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hsum.le (by positivity), ← Real.rpow_mul hN.le]
      congr 2; dsimp only [w1]; ring
    have hv : v ^ w2 = (α + β) ^ w2 * (B / α) ^ w2 * D ^ (-(α * β / (α + β))) := by
      have : v = (α + β) * (B / α) * D ^ (-β) := by dsimp only [v]; ring
      rw [this, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hsum.le (by positivity), ← Real.rpow_mul hD.le]
      congr 2; dsimp only [w2]; ring
    rw [hu, hv]
    have hwp : (α + β) ^ w1 * (α + β) ^ w2 = α + β := by
      rw [← Real.rpow_add hsum, hwsum, Real.rpow_one]
    have hNDp : N ^ (-(α * β / (α + β))) * D ^ (-(α * β / (α + β))) =
        (C / 6) ^ (-(α * β / (α + β))) := by
      rw [← Real.mul_rpow hN.le hD.le, hND]
    calc (α + β) ^ w1 * (A / β) ^ w1 * N ^ (-(α * β / (α + β))) *
          ((α + β) ^ w2 * (B / α) ^ w2 * D ^ (-(α * β / (α + β))))
        = ((α + β) ^ w1 * (α + β) ^ w2) * (A / β) ^ w1 * (B / α) ^ w2 *
          (N ^ (-(α * β / (α + β))) * D ^ (-(α * β / (α + β)))) := by ring
      _ = (α + β) * (A / β) ^ w1 * (B / α) ^ w2 * (C / 6) ^ (-(α * β / (α + β))) := by
          rw [hwp, hNDp]
  have hstar_eq : chinchillaLoss E A B α β Nstar Dstar = Lstar := by
    let u := ((α + β) / β) * A * Nstar ^ (-α)
    let v := ((α + β) / α) * B * Dstar ^ (-β)
    have huv : u = v := by
      dsimp only [u, v]
      field_simp [hα.ne', hβ.ne'] at hbal ⊢; nlinarith
    have hg := hgeom Nstar Dstar hNpos hDpos hbudget
    dsimp only at hg
    have hu_g : u ^ w1 * v ^ w2 = u := by
      rw [← huv, ← Real.rpow_add (by dsimp only [u]; positivity), hwsum, Real.rpow_one]
    have hlin : w1 * u + w2 * v = A * Nstar ^ (-α) + B * Dstar ^ (-β) := by
      dsimp only [w1, w2, u, v]; field_simp [hsum.ne', hα.ne', hβ.ne']
    have hu_lin : w1 * u + w2 * v = u := by rw [← huv, ← add_mul, hwsum, one_mul]
    unfold chinchillaLoss Lstar
    linarith [hu_g, hlin, hu_lin, hg]
  refine ⟨hNpos, hDpos, hbudget, hbal, hstar_eq, fun N D hN hD hbud => ?_⟩
  let u := ((α + β) / β) * A * N ^ (-α)
  let v := ((α + β) / α) * B * D ^ (-β)
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  have hg := hgeom N D hN hD hbud
  dsimp only at hg
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le hu_pos.le hv_pos.le hwsum
  have hlin : w1 * u + w2 * v = A * N ^ (-α) + B * D ^ (-β) := by
    dsimp only [w1, w2, u, v]; field_simp [hsum.ne', hα.ne', hβ.ne']
  have hle : Lstar ≤ chinchillaLoss E A B α β N D := by
    unfold chinchillaLoss Lstar; linarith [hamgm, hg, hlin]
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have heq_amgm : u ^ w1 * v ^ w2 = w1 * u + w2 * v := by
      unfold chinchillaLoss Lstar at heq; linarith [hg, hlin]
    have huv : u = v := by
      by_contra hne
      set m : ℝ := w1 * u + w2 * v
      have hm_pos : 0 < m := by positivity
      have hlog_eq : w1 * Real.log (u / m) + w2 * Real.log (v / m) = 0 := by
        have h1 : Real.log (u ^ w1 * v ^ w2) = Real.log m := by rw [heq_amgm]
        rw [Real.log_mul (Real.rpow_pos_of_pos hu_pos w1).ne' (Real.rpow_pos_of_pos hv_pos w2).ne',
          Real.log_rpow hu_pos, Real.log_rpow hv_pos] at h1
        rw [Real.log_div hu_pos.ne' hm_pos.ne', Real.log_div hv_pos.ne' hm_pos.ne', mul_sub, mul_sub]
        have hmlog : w1 * Real.log m + w2 * Real.log m = Real.log m := by
          rw [← add_mul, hwsum, one_mul]
        linarith
      have hne_u : u / m ≠ 1 := fun h => hne (by
        have h1 : u = m := (div_eq_one_iff_eq hm_pos.ne').mp h
        have h2 : w1 * u + w2 * u = u := by rw [← add_mul, hwsum, one_mul]
        have h3 : w2 * (u - v) = 0 := by dsimp only [m] at h1; linarith
        linarith [(mul_eq_zero.mp h3).resolve_left hw2.ne'])
      have hlt_u : Real.log (u / m) < u / m - 1 := Real.log_lt_sub_one_of_pos (div_pos hu_pos hm_pos) hne_u
      have hle_v : Real.log (v / m) ≤ v / m - 1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hm_pos)
      have hsum_rhs : w1 * (u / m - 1) + w2 * (v / m - 1) = 0 := by
        have hm_eq : w1 * u + w2 * v = m := rfl
        have hws : w1 * m + w2 * m = m := by rw [← add_mul, hwsum, one_mul]
        field_simp [hm_pos.ne']; linarith
      have hs1 := mul_lt_mul_of_pos_left hlt_u hw1
      have hs2 := mul_le_mul_of_nonneg_left hle_v hw2.le
      linarith
    have hbal_ND : α * A * N ^ (-α) = β * B * D ^ (-β) := by
      dsimp only [u, v] at huv
      have h1 : (α + β) / β * A * N ^ (-α) * (α * β) = (α + β) / α * B * D ^ (-β) * (α * β) := by
        rw [huv]
      have h2 : (α + β) * (α * A * N ^ (-α)) = (α + β) * (β * B * D ^ (-β)) := by
        field_simp [hα.ne', hβ.ne'] at h1 ⊢; linarith
      exact mul_left_cancel₀ hsum.ne' h2
    have hNpow_ND : N ^ (α + β) = (α * A / (β * B)) * (C / 6) ^ β := by
      have hND : N * D = C / 6 := by linarith
      have hD_eq : D = (C / 6) / N := (eq_div_iff hN.ne').mpr (by linarith)
      rw [hD_eq, Real.rpow_neg hN.le, Real.rpow_neg (by positivity : 0 ≤ (C / 6) / N),
        Real.div_rpow hC6.le hN.le, inv_div] at hbal_ND
      rw [Real.rpow_add hN]
      have hNpα : 0 < N ^ α := Real.rpow_pos_of_pos hN α
      have hCpβ : 0 < (C / 6) ^ β := Real.rpow_pos_of_pos hC6 β
      have hmul : α * A * (C / 6) ^ β = β * B * (N ^ α * N ^ β) := by
        have h1 : α * A * (N ^ α)⁻¹ * (N ^ α * (C / 6) ^ β) =
            β * B * (N ^ β / (C / 6) ^ β) * (N ^ α * (C / 6) ^ β) := by rw [hbal_ND]
        have hl : α * A * (N ^ α)⁻¹ * (N ^ α * (C / 6) ^ β) = α * A * (C / 6) ^ β := by
          field_simp [hNpα.ne']
        have hr : β * B * (N ^ β / (C / 6) ^ β) * (N ^ α * (C / 6) ^ β) =
            β * B * (N ^ α * N ^ β) := by
          field_simp [hCpβ.ne']
        linarith
      have hβB : β * B ≠ 0 := by positivity
      calc N ^ α * N ^ β = (β * B * (N ^ α * N ^ β)) / (β * B) := by field_simp [hβB]
        _ = (α * A * (C / 6) ^ β) / (β * B) := by rw [← hmul]
        _ = (α * A / (β * B)) * (C / 6) ^ β := by ring
    have hN_eq : N = Nstar := by
      have h := congr_arg (fun x : ℝ => x ^ (1 / (α + β))) (hNpow_ND.trans hNpow.symm)
      have hl : (N ^ (α + β)) ^ (1 / (α + β)) = N := by
        rw [← Real.rpow_mul hN.le]; have : (α + β) * (1 / (α + β)) = 1 := by field_simp [hsum.ne']
        rw [this, Real.rpow_one]
      have hr : (Nstar ^ (α + β)) ^ (1 / (α + β)) = Nstar := by
        rw [← Real.rpow_mul hNpos.le]; have : (α + β) * (1 / (α + β)) = 1 := by field_simp [hsum.ne']
        rw [this, Real.rpow_one]
      dsimp only at h
      rwa [hl, hr] at h
    exact ⟨hN_eq, by dsimp only [Dstar]; rw [← hN_eq]; field_simp [hN.ne']; linarith⟩
  · rintro ⟨rfl, rfl⟩; exact hstar_eq

/-- **Suboptimal Compute Allocation Penalty**:
Any unbalanced scaling law `N ∝ C^p, D ∝ C^{1-p}` with `p ≠ β / (α + β)` achieves strictly worse
exponent `min(α p, β (1 - p)) < α β / (α + β)`! -/
theorem chinchilla_suboptimal_exponent_gap {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hne : p ≠ β / (α + β)) :
    min (α * p) (β * (1 - p)) < α * β / (α + β) := by
  have hsum : 0 < α + β := by linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine lt_of_le_of_lt (min_le_left _ _) ?_
    have : p * (α + β) < β := (lt_div_iff₀ hsum).mp hlt
    rw [lt_div_iff₀ hsum]; nlinarith
  · refine lt_of_le_of_lt (min_le_right _ _) ?_
    have : β < p * (α + β) := (div_lt_iff₀ hsum).mp hgt
    rw [lt_div_iff₀ hsum]; nlinarith

/-! ### Part 3: Exact Discrete 1D Heaviside & ReLU Neural-Network NTK Spectral Emergence -/

/-- Discrete 1D Heaviside/step feature matrix `H_{i,j} = 1_{j ≤ i}`. -/
def heavisideMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if j ≤ i then 1 else 0

/-- Discrete 1D ReLU feature matrix `R_{i,j} = max(i - j + 1, 0)` (`(H²)`). -/
def reluMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if j ≤ i then ((i.val - j.val + 1 : ℕ) : ℝ) else 0

/-- Backward first-difference matrix `D_{i,i} = 1, D_{i,i-1} = -1`. -/
def diffMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if i = j then 1 else if j.val + 1 = i.val then -1 else 0

/-- **Exact Heaviside / Brownian-Motion Neural-Net NTK**: `(H Hᵀ)_{i,j} = min(i, j) + 1`. -/
theorem heaviside_ntk_eq_min (N : ℕ) (i j : Fin N) :
    (heavisideMat N * (heavisideMat N)ᵀ) i j = ((min i.val j.val + 1 : ℕ) : ℝ) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, heavisideMat]
  have hterm : ∀ k : Fin N,
      (if k ≤ i then (1 : ℝ) else 0) * (if k ≤ j then (1 : ℝ) else 0) =
      if k.val ≤ min i.val j.val then 1 else 0 := fun k => by
    by_cases h1 : k ≤ i <;> by_cases h2 : k ≤ j
    · have hm : k.val ≤ min i.val j.val := le_min h1 h2
      simp [h1, h2, hm]
    · have hm : ¬ (k.val ≤ min i.val j.val) := fun h => h2 (le_trans h (min_le_right _ _))
      simp [h1, h2, hm]
    · have hm : ¬ (k.val ≤ min i.val j.val) := fun h => h1 (le_trans h (min_le_left _ _))
      simp [h1, h2, hm]
    · have hm : ¬ (k.val ≤ min i.val j.val) := fun h => h1 (le_trans h (min_le_left _ _))
      simp [h1, h2, hm]
  simp_rw [hterm, Finset.sum_boole]
  have hcard : (Finset.univ.filter fun k : Fin N => k.val ≤ min i.val j.val).card =
      min i.val j.val + 1 := by
    have : (Finset.univ.filter fun k : Fin N => k.val ≤ min i.val j.val).card =
        (Finset.range (min i.val j.val + 1)).card :=
      Finset.card_bij (fun k _ => k.val)
        (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2))
        (fun _ _ _ _ h => Fin.ext h)
        (fun m hm =>
          have hml : m ≤ min i.val j.val := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
          ⟨⟨m, lt_of_le_of_lt (le_trans hml (min_le_left _ _)) i.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hml⟩, rfl⟩)
    simpa using this
  exact_mod_cast hcard

/-- Exact inverse identity `D * H = I_N`. -/
theorem diffMat_mul_heavisideMat (N : ℕ) : diffMat N * heavisideMat N = 1 := by
  ext i j
  simp only [Matrix.mul_apply, diffMat, heavisideMat, Matrix.one_apply]
  by_cases hi0 : i.val = 0
  · rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : ¬ (j ≤ i) := by
          intro hle; apply hij; exact Fin.ext (by change j.val ≤ i.val at hle; omega)
        simp [hij, hne]
    · intro k _ hk
      have hno : ¬ (k.val + 1 = i.val) := by omega
      simp [hk.symm, hno]
    · intro h; exact absurd (Finset.mem_univ _) h
  · let ip : Fin N := ⟨i.val - 1, by omega⟩
    have hne_ip : i ≠ ip := fun h => by have := congr_arg Fin.val h; dsimp only [ip] at this; omega
    have hip_eq : ip.val + 1 = i.val := by dsimp only [ip]; omega
    rw [Finset.sum_eq_add i ip hne_ip]
    · by_cases hij : i = j
      · subst hij
        have hnot : ¬ (i ≤ ip) := by change ¬ (i.val ≤ i.val - 1); omega
        simp [hne_ip, hip_eq, hnot]
      · by_cases hji : j ≤ i
        · have hjip : j ≤ ip := by change j.val ≤ i.val - 1; have : j.val ≠ i.val := fun h => hij (Fin.ext h.symm); change j.val ≤ i.val at hji; omega
          simp [hij, hne_ip, hip_eq, hji, hjip]
        · have hnot : ¬ (j ≤ ip) := fun h => hji (le_trans h (by change i.val - 1 ≤ i.val; omega))
          simp [hij, hne_ip, hip_eq, hji, hnot]
    · intro k _ ⟨hki, hkip⟩
      have hno : ¬ (k.val + 1 = i.val) := fun h => hkip (Fin.ext (by dsimp only [ip]; omega))
      simp [hki.symm, hno]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact First Derivative of Discrete ReLU**: `D * R = H`. -/
theorem diffMat_mul_reluMat (N : ℕ) : diffMat N * reluMat N = heavisideMat N := by
  ext i j
  simp only [Matrix.mul_apply, diffMat, reluMat, heavisideMat]
  by_cases hi0 : i.val = 0
  · rw [Finset.sum_eq_single i]
    · by_cases hji : j ≤ i
      · have heq : i.val = j.val := by change j.val ≤ i.val at hji; omega
        simp [hji, heq]
      · simp [hji]
    · intro k _ hk; simp [hk.symm, hi0]
    · intro h; exact absurd (Finset.mem_univ _) h
  · let ip : Fin N := ⟨i.val - 1, by omega⟩
    have hne_ip : i ≠ ip := fun h => by have := congr_arg Fin.val h; dsimp only [ip] at this; omega
    have hip_eq : ip.val + 1 = i.val := by dsimp only [ip]; omega
    rw [Finset.sum_eq_add i ip hne_ip]
    · by_cases hji : j ≤ i
      · by_cases hjip : j ≤ ip
        · simp only [↓reduceIte, hne_ip, hip_eq, hji, hjip, one_mul, neg_one_mul]
          have hcast : ((i.val - j.val + 1 : ℕ) : ℝ) - ((ip.val - j.val + 1 : ℕ) : ℝ) = 1 := by
            have : i.val - j.val = (ip.val - j.val) + 1 := by dsimp only [ip]; change j.val ≤ i.val - 1 at hjip; omega
            rw [this]; push_cast; ring
          linarith
        · have heq : j.val = i.val := by change j.val ≤ i.val at hji; change ¬ (j.val ≤ i.val - 1) at hjip; omega
          simp [hne_ip, hip_eq, hji, hjip, heq]
      · have hjip : ¬ (j ≤ ip) := fun h => hji (le_trans h (by change i.val - 1 ≤ i.val; omega))
        simp [hne_ip, hip_eq, hji, hjip]
    · intro k _ ⟨hki, hkip⟩
      have hno : ¬ (k.val + 1 = i.val) := fun h => hkip (Fin.ext (by dsimp only [ip]; omega))
      simp [hki.symm, hno]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact 4th-Order Green's Inverse of Discrete 1D ReLU NTK**:
`D² * R = I_N` and `(R * Rᵀ) * ((D²)ᵀ * D²) = I_N`! -/
theorem diffMat_sq_mul_reluMat (N : ℕ) :
    (diffMat N * diffMat N) * reluMat N = 1 ∧
    (reluMat N * (reluMat N)ᵀ) * (((diffMat N * diffMat N)ᵀ) * (diffMat N * diffMat N)) = 1 := by
  have h1 : (diffMat N * diffMat N) * reluMat N = 1 := by
    rw [Matrix.mul_assoc, diffMat_mul_reluMat, diffMat_mul_heavisideMat]
  have hrt : (reluMat N)ᵀ * (diffMat N * diffMat N)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  have hr_inv : reluMat N * (diffMat N * diffMat N) = 1 := Matrix.mul_eq_one_comm.mp h1
  refine ⟨h1, ?_⟩
  calc (reluMat N * (reluMat N)ᵀ) * ((diffMat N * diffMat N)ᵀ * (diffMat N * diffMat N))
      = reluMat N * ((reluMat N)ᵀ * (diffMat N * diffMat N)ᵀ) * (diffMat N * diffMat N) := by
        simp only [Matrix.mul_assoc]
    _ = reluMat N * (diffMat N * diffMat N) := by rw [hrt, Matrix.mul_one]
    _ = 1 := hr_inv

/-- **Exact Closed-Form Eigenvector & Eigenvalue of the 1D Heaviside Neural-Net NTK `H Hᵀ`**:
For ALL `N ≥ 1` and ALL `k : Fin N`, setting `θ = (2k + 1) π / (2N + 1)` and `v_k(j) = sin((j+1)θ)`:
`(Dᵀ D) v_k = 4 sin²(θ/2) v_k` AND **`(H Hᵀ) v_k = (4 sin²(θ/2))⁻¹ v_k`**! -/
theorem heaviside_ntk_exact_eig {N : ℕ} (k : Fin N) :
    let θ : ℝ := (2 * (k.val : ℝ) + 1) * Real.pi / (2 * (N : ℝ) + 1)
    let v : Fin N → ℝ := fun j => Real.sin (((j.val : ℝ) + 1) * θ)
    let μ : ℝ := 4 * Real.sin (θ / 2) ^ 2
    0 < μ ∧
    ((diffMat N)ᵀ * diffMat N).mulVec v = μ • v ∧
    (heavisideMat N * (heavisideMat N)ᵀ).mulVec v = μ⁻¹ • v := by
  intro θ v μ
  have hden : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt : θ < Real.pi := by
    dsimp only [θ]; rw [div_lt_iff₀ hden]
    have hk : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    nlinarith [Real.pi_pos]
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity
  have htrig : ∀ j : ℕ,
      2 * Real.sin (((j : ℝ) + 1) * θ) - Real.sin ((j : ℝ) * θ) - Real.sin (((j : ℝ) + 2) * θ) =
      μ * Real.sin (((j : ℝ) + 1) * θ) := fun j => by
    have h1 : Real.sin ((j : ℝ) * θ) + Real.sin (((j : ℝ) + 2) * θ) =
        2 * Real.sin (((j : ℝ) + 1) * θ) * Real.cos θ := by
      have ha : ((j : ℝ) * θ + ((j : ℝ) + 2) * θ) / 2 = ((j : ℝ) + 1) * θ := by ring
      have hb : ((j : ℝ) * θ - ((j : ℝ) + 2) * θ) / 2 = -θ := by ring
      rw [Real.sin_add_sin, ha, hb, Real.cos_neg]
    have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    dsimp only [μ]
    calc 2 * Real.sin (((j : ℝ) + 1) * θ) - Real.sin ((j : ℝ) * θ) - Real.sin (((j : ℝ) + 2) * θ)
        = 2 * Real.sin (((j : ℝ) + 1) * θ) - (Real.sin ((j : ℝ) * θ) + Real.sin (((j : ℝ) + 2) * θ)) := by ring
      _ = 2 * Real.sin (((j : ℝ) + 1) * θ) * (1 - Real.cos θ) := by rw [h1]; ring
      _ = 4 * Real.sin (θ / 2) ^ 2 * Real.sin (((j : ℝ) + 1) * θ) := by rw [hcos]; ring
  have hDv : ∀ i : Fin N, (diffMat N).mulVec v i =
      if i.val = 0 then v i else v i - Real.sin ((i.val : ℝ) * θ) := fun i => by
    simp only [Matrix.mulVec, dotProduct, diffMat]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hi0, ↓reduceIte]
      let ip : Fin N := ⟨i.val - 1, by omega⟩
      have hne_ip : i ≠ ip := fun h => by have := congr_arg Fin.val h; dsimp only [ip] at this; omega
      have hip_eq : ip.val + 1 = i.val := by dsimp only [ip]; omega
      rw [Finset.sum_eq_add i ip hne_ip]
      · simp only [↓reduceIte, hne_ip, hip_eq, one_mul, neg_one_mul]
        have : (ip.val : ℝ) + 1 = (i.val : ℝ) := by exact_mod_cast hip_eq
        dsimp only [v]; rw [this]; ring
      · intro j _ ⟨hji, hjip⟩
        have hno : ¬ (j.val + 1 = i.val) := fun h => hjip (Fin.ext (by dsimp only [ip]; omega))
        simp [hji.symm, hno]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
  have hDtD : ((diffMat N)ᵀ * diffMat N).mulVec v = μ • v := by
    rw [← Matrix.mulVec_mulVec]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hlast : i.val + 1 = N
    · rw [Finset.sum_eq_single i]
      · have hdiag : diffMat N i i = 1 := by simp [diffMat]
        rw [hdiag, one_mul]
        change (diffMat N).mulVec v i = μ * v i
        rw [hDv i]
        have hbd : Real.sin (((i.val : ℝ) + 2) * θ) = Real.sin (((i.val : ℝ) + 1) * θ) := by
          have hsum_ang : ((i.val : ℝ) + 2) * θ + ((i.val : ℝ) + 1) * θ = (2 * (k.val : ℝ) + 1) * Real.pi := by
            have hN_eq : (i.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hlast
            dsimp only [θ]; rw [hN_eq]; field_simp [hden.ne']; linarith
          rw [show ((i.val : ℝ) + 2) * θ = (Real.pi - ((i.val : ℝ) + 1) * θ) + (k.val : ℤ) * (2 * Real.pi) by push_cast; linarith,
            Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]
        have ht := htrig i.val
        rw [hbd] at ht
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte, Nat.cast_zero, zero_mul, Real.sin_zero, sub_zero] at ht ⊢
          dsimp only [v]; simp only [hi0, Nat.cast_zero]; linarith
        · simp only [hi0, ↓reduceIte]; dsimp only [v]; linarith
      · intro j _ hji
        have hno : ¬ (i.val + 1 = j.val) := by omega
        simp [diffMat, hji, hno]
      · intro h; exact absurd (Finset.mem_univ _) h
    · let inxt : Fin N := ⟨i.val + 1, by omega⟩
      have hne_nx : i ≠ inxt := fun h => by have := congr_arg Fin.val h; dsimp only [inxt] at this; omega
      have hnx_eq : i.val + 1 = inxt.val := rfl
      rw [Finset.sum_eq_add i inxt hne_nx]
      · have hdiag : diffMat N i i = 1 := by simp [diffMat]
        have hoff : diffMat N inxt i = -1 := by simp [diffMat, hne_nx.symm, hnx_eq]
        rw [hdiag, hoff, one_mul, neg_one_mul]
        change (diffMat N).mulVec v i + -(diffMat N).mulVec v inxt = μ * v i
        rw [hDv i, hDv inxt]
        have hinxt0 : ¬ (inxt.val = 0) := by dsimp only [inxt]; omega
        simp only [hinxt0, ↓reduceIte]
        have hnx_c : (inxt.val : ℝ) = (i.val : ℝ) + 1 := by dsimp only [inxt]; push_cast; ring
        have hnx_c2 : (inxt.val : ℝ) + 1 = (i.val : ℝ) + 2 := by linarith
        have ht := htrig i.val
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte, Nat.cast_zero, zero_mul, Real.sin_zero, sub_zero] at ht ⊢
          dsimp only [v]; rw [hnx_c, show (i.val : ℝ) + 1 + 1 = (i.val : ℝ) + 2 by ring]
          simp only [hi0, Nat.cast_zero]; linarith
        · simp only [hi0, ↓reduceIte]; dsimp only [v]
          rw [hnx_c, show (i.val : ℝ) + 1 + 1 = (i.val : ℝ) + 2 by ring]; linarith
      · intro j _ ⟨hji, hjn⟩
        have hno : ¬ (i.val + 1 = j.val) := fun h => hjn (Fin.ext (by dsimp only [inxt]; omega))
        simp [diffMat, hji, hno]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
  have hinv : (heavisideMat N * (heavisideMat N)ᵀ) * ((diffMat N)ᵀ * diffMat N) = 1 := by
    have hDH := diffMat_mul_heavisideMat N
    have hHD : heavisideMat N * diffMat N = 1 := Matrix.mul_eq_one_comm.mp hDH
    have hHtDt : (heavisideMat N)ᵀ * (diffMat N)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hDH, Matrix.transpose_one]
    calc (heavisideMat N * (heavisideMat N)ᵀ) * ((diffMat N)ᵀ * diffMat N)
        = heavisideMat N * ((heavisideMat N)ᵀ * (diffMat N)ᵀ) * diffMat N := by simp only [Matrix.mul_assoc]
      _ = heavisideMat N * diffMat N := by rw [hHtDt, Matrix.mul_one]
      _ = 1 := hHD
  have hKv : (heavisideMat N * (heavisideMat N)ᵀ).mulVec v = μ⁻¹ • v := by
    have h1 := congr_arg (heavisideMat N * (heavisideMat N)ᵀ).mulVec hDtD
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congr_arg (μ⁻¹ • ·) h1
    simp only [smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul] at h2
    exact h2.symm
  exact ⟨hμ_pos, hDtD, hKv⟩

/-- **First-Principles `a = 2` Heaviside Neural-Net NTK Scaling Law (`Θ(t^{-(b-1)/2})`)**:
Normalizing `H Hᵀ`'s exact eigenvalues by `(2N + 1)^{-2}` yields exact two-sided `m^{-2}` bounds
`1/(4 π²) m^{-2} ≤ λ̃_m ≤ m^{-2}` for ALL `1 ≤ m ≤ N`, bridged straight into `M32.spectral_transfer_to_m04`! -/
theorem heaviside_ntk_emergent_scaling {N : ℕ} {b : ℝ} (hN : 1 ≤ N) (hb : 1 < b) :
    let lam : ℕ → ℝ := fun m =>
      if 1 ≤ m ∧ m ≤ N then
        ((2 * (N : ℝ) + 1) ^ 2 * 4 *
          Real.sin ((2 * ((m - 1 : ℕ) : ℝ) + 1) * Real.pi / (2 * (2 * (N : ℝ) + 1))) ^ 2)⁻¹
      else 0
    let cSq : ℕ → ℝ := fun m => (m : ℝ) ^ (-b)
    let γ : ℝ := (b - 1) / 2
    let p : ℕ := Nat.ceil (b / 2)
    let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * 2 - b + 1) +
        (1 + 1 / (b - 1))
    let κ_lo : ℝ := 1 / (4 * Real.pi ^ 2)
    (∀ m ∈ Finset.Icc 1 N, κ_lo * (m : ℝ) ^ (-(2 : ℝ)) ≤ lam m ∧ lam m ≤ 1 * (m : ℝ) ^ (-(2 : ℝ))) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_lo * t →
      generalSpectralLoss lam cSq N t ≤ c_hi * (κ_lo * t) ^ (-γ)) ∧
    (∀ t : ℝ, 0 ≤ t → 1 ≤ t → 2 * Nat.ceil (t ^ (1 / (2 : ℝ))) ≤ N →
      c_lo * t ^ (-γ) ≤ generalSpectralLoss lam cSq N t) := by
  intro lam cSq γ p c_lo c_hi κ_lo
  have hband : ∀ m ∈ Finset.Icc 1 N,
      κ_lo * (m : ℝ) ^ (-(2 : ℝ)) ≤ lam m ∧ lam m ≤ 1 * (m : ℝ) ^ (-(2 : ℝ)) := fun m hm => by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    have hden : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    set u : ℝ := (2 * ((m - 1 : ℕ) : ℝ) + 1) * Real.pi / (2 * (2 * (N : ℝ) + 1))
    have h2m1 : 2 * ((m - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) - 1 := by
      have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hm1
      linarith
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h2m_pos : 0 < 2 * (m : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm1]
    have hu_pos : 0 < u := by dsimp only [u]; rw [h2m1]; positivity
    have hu_hi : u ≤ Real.pi / 2 := by
      dsimp only [u]; rw [h2m1, div_le_iff₀ (by positivity)]
      have hm_le : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
      nlinarith [Real.pi_pos]
    have hlo : 2 / Real.pi * u ≤ Real.sin u := Real.mul_le_sin hu_pos.le hu_hi
    have hhi : Real.sin u ≤ u := Real.sin_le hu_pos.le
    have hlo_eq : 2 / Real.pi * u = (2 * (m : ℝ) - 1) / (2 * (N : ℝ) + 1) := by
      dsimp only [u]; rw [h2m1]; field_simp [Real.pi_pos.ne', hden.ne']
    rw [hlo_eq] at hlo
    have hsq_lo : (2 * (m : ℝ) - 1) ^ 2 ≤ (2 * (N : ℝ) + 1) ^ 2 * 4 * Real.sin u ^ 2 := by
      have hs := pow_le_pow_left₀ (by positivity) hlo 2
      have h1 : (2 * (m : ℝ) - 1) ^ 2 ≤ (2 * (N : ℝ) + 1) ^ 2 * Real.sin u ^ 2 := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hden)] at hs; linarith
      nlinarith [mul_nonneg (sq_nonneg (2 * (N : ℝ) + 1)) (sq_nonneg (Real.sin u))]
    have hsq_hi : (2 * (N : ℝ) + 1) ^ 2 * 4 * Real.sin u ^ 2 ≤ Real.pi ^ 2 * (2 * (m : ℝ) - 1) ^ 2 := by
      have hs := pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hu_pos.le (by linarith [Real.pi_pos])) hhi 2
      have hu2 : (2 * (N : ℝ) + 1) ^ 2 * 4 * u ^ 2 = Real.pi ^ 2 * (2 * (m : ℝ) - 1) ^ 2 := by
        dsimp only [u]; rw [h2m1]; field_simp [hden.ne']; ring
      have := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2 * (N : ℝ) + 1) ^ 2 * 4); linarith
    have hlam_eq : lam m = ((2 * (N : ℝ) + 1) ^ 2 * 4 * Real.sin u ^ 2)⁻¹ := by
      simp only [lam, hm1, hmN, and_self, ↓reduceIte, u]
    have hmp2 : (m : ℝ) ^ (-(2 : ℝ)) = ((m : ℝ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hm_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hm_le_2m1 : (m : ℝ) ≤ 2 * (m : ℝ) - 1 := by
      linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm1]
    have h2m1_le_2m : 2 * (m : ℝ) - 1 ≤ 2 * (m : ℝ) := by linarith
    rw [hlam_eq, hmp2]
    constructor
    · have hbd : (2 * (N : ℝ) + 1) ^ 2 * 4 * Real.sin u ^ 2 ≤ 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 := by
        have hsq2 : (2 * (m : ℝ) - 1) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
        have h := mul_le_mul_of_nonneg_left hsq2 (sq_nonneg Real.pi); linarith
      have hpos : 0 < (2 * (N : ℝ) + 1) ^ 2 * 4 * Real.sin u ^ 2 := lt_of_lt_of_le (sq_pos_of_pos h2m_pos) hsq_lo
      have : (4 * Real.pi ^ 2 * (m : ℝ) ^ 2)⁻¹ ≤ ((2 * (N : ℝ) + 1) ^ 2 * 4 * Real.sin u ^ 2)⁻¹ :=
        inv_anti₀ hpos hbd
      calc κ_lo * ((m : ℝ) ^ 2)⁻¹ = (4 * Real.pi ^ 2 * (m : ℝ) ^ 2)⁻¹ := by dsimp only [κ_lo]; ring
        _ ≤ _ := this
    · have hbd : (m : ℝ) ^ 2 ≤ (2 * (N : ℝ) + 1) ^ 2 * 4 * Real.sin u ^ 2 := by nlinarith
      rw [one_mul]; exact inv_anti₀ (sq_pos_of_pos hm_pos) hbd
  have htr := spectral_transfer_to_m04 (a := 2) (b := b)
    (κ_lo := κ_lo) (κ_hi := 1) (μ_lo := 1) (μ_hi := 1)
    (lam := lam) (cSq := cSq) (M := N)
    (by norm_num) hb (by dsimp only [κ_lo]; positivity) (by norm_num) (by norm_num) (by norm_num)
    (fun m hm => (hband m hm).1)
    (fun m hm => (hband m hm).2)
    (fun m _ => by simp [cSq])
    (fun m _ => by simp [cSq])
  exact ⟨hband, fun t ht h1 => by simpa only [one_mul] using htr.1 t ht h1,
    fun t ht h1 hM => by simpa only [one_mul] using htr.2 t ht (by linarith) (by simpa only [one_mul] using hM)⟩

/-! ### Part 4: Concrete Witness -/

/-- **M42 Comprehensive Witness**:
1. Curse of dimensionality (`s = 2, α = 1`): `d = 1` (`3/2`) `>` `d = 2` (`1`) `>` `d = 3` (`1/2`);
2. Chinchilla (`A = B = 1, α = β = 1, C = 24`): unique optimal `N* = D* = 2`, `L* = 1`,
   strictly beating unbalanced `(4, 1)` (`L = 5/4 > 1`);
3. Discrete `N = 3` Heaviside/ReLU NTK identities (`(H Hᵀ) 1 2 = 2`, `D² R = I₃`, `K_ReLU⁻¹ = (D²)ᵀ D²`). -/
theorem m42_multidim_chinchilla_relu_ntk_witness :
    ((2 * (2 : ℝ) - 3) / (2 * 1) < (2 * (2 : ℝ) - 2) / (2 * 1) ∧
     (2 * (2 : ℝ) - 2) / (2 * 1) < (2 * (2 : ℝ) - 1) / (2 * 1)) ∧
    (chinchillaLoss 0 1 1 1 1 2 2 = 1 ∧ chinchillaLoss 0 1 1 1 1 4 1 = 5 / 4 ∧
     ∀ N D : ℝ, 0 < N → 0 < D → 6 * N * D = 24 →
       1 ≤ chinchillaLoss 0 1 1 1 1 N D ∧
       (chinchillaLoss 0 1 1 1 1 N D = 1 ↔ N = 2 ∧ D = 2)) ∧
    ((heavisideMat 3 * (heavisideMat 3)ᵀ) 1 2 = 2 ∧
     (diffMat 3 * diffMat 3) * reluMat 3 = 1 ∧
     (reluMat 3 * (reluMat 3)ᵀ) * (((diffMat 3 * diffMat 3)ᵀ) * (diffMat 3 * diffMat 3)) = 1) := by
  have hc := chinchilla_optimal_allocation_exact (E := (0 : ℝ)) (A := (1 : ℝ)) (B := (1 : ℝ))
    (α := (1 : ℝ)) (β := (1 : ℝ)) (C := (24 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hc
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  have hN2 : ((1 * 1 / (1 * 1) * (24 / 6 : ℝ) ^ (1 : ℝ)) ^ (1 / (1 + 1 : ℝ))) = 2 := by
    rw [show (1 * 1 / (1 * 1) * (24 / 6 : ℝ) ^ (1 : ℝ)) = 4 by norm_num,
      show (1 / (1 + 1 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, hsqrt4]
  have hD2 : ((24 : ℝ) / 6) / 2 = 2 := by norm_num
  have hL1 : (0 : ℝ) + (1 + 1) * (1 / 1 : ℝ) ^ (1 / (1 + 1 : ℝ)) * (1 / 1 : ℝ) ^ (1 / (1 + 1 : ℝ)) *
      (24 / 6 : ℝ) ^ (-(1 * 1 / (1 + 1 : ℝ))) = 1 := by
    rw [show (1 / 1 : ℝ) = 1 by norm_num, Real.one_rpow,
      show (24 / 6 : ℝ) = 4 by norm_num,
      show (-(1 * 1 / (1 + 1 : ℝ))) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow, hsqrt4]
    norm_num
  rw [hN2, hD2, hL1] at hc
  refine ⟨⟨by simpa only [Nat.cast_ofNat] using
              curse_of_dim_exponent_drop (α := (1 : ℝ)) (s := (2 : ℝ)) (by decide : 2 < 3) (by norm_num),
           by simpa only [Nat.cast_ofNat, Nat.cast_one] using
              curse_of_dim_exponent_drop (α := (1 : ℝ)) (s := (2 : ℝ)) (by decide : 1 < 2) (by norm_num)⟩,
    ⟨hc.2.2.2.2.1, by simp [chinchillaLoss, Real.rpow_neg_one]; norm_num, hc.2.2.2.2.2⟩,
    ⟨by rw [heaviside_ntk_eq_min]; norm_num, (diffMat_sq_mul_reluMat 3).1, (diffMat_sq_mul_reluMat 3).2⟩⟩

end TheoryLab.NNSubRiemannian.M42ScalingAndNTK
