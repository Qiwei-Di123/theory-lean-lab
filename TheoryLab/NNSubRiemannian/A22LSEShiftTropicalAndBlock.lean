import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A19MeanCenterLoRAAndSoftplusRes
import TheoryLab.NNSubRiemannian.A21LoRASoupRoPEQKAndBlock
import TheoryLab.NNSubRiemannian.M22LSEDualityAndEnsemble

/-!
# A22 (`A01 × A04 × A06 × A17 × A18 × A19 × A20 × A21 × M22` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — **120th Lean File Milestone!**):
# `LogSumExp` Shift-Equivariance & `ℓ_∞` `1`-Lipschitzness, Tropical `max` Temperature Sandwich & Shift-Invariant `LayerNorm → unitProj → vecSoftplus` Block

Reaches the **120th Lean file milestone** by proving three exact stability theorems uniting `M22`, `A18`, `A19`, `A20`, and `A21`:

1. **`LogSumExp` Shift Equivariance, `Softmax` Shift Invariance & `ℓ_∞` `1`-Lipschitzness
   (`lse_shift_and_smax_invariance`)**:
   - Reuses `M22.lseVec` and `M22.smaxVec`.
   - For ANY `K ≥ 1`, logits `z, w : Fin K → ℝ`, and `c, M : ℝ`:
     - Exact translation equivariance: **`lseVec (fun i => z i + c) = lseVec z + c`**;
     - Exact softmax shift invariance: **`smaxVec (fun i => z i + c) = smaxVec z`**;
     - Global `ℓ_∞` `1`-Lipschitzness: **`(∀ i, |z i - w i| ≤ M) → |lseVec z - lseVec w| ≤ M`**!

2. **Tropical `Max` Sandwich & Inverse-Temperature `β` Convergence (`lse_max_sandwich`)**:
   - For ANY `K ≥ 1`, `z : Fin K → ℝ`, and `zMax` with `∀ i, z i ≤ zMax` and `∃ i₀, z i₀ = zMax`:
     - Exact sandwich: **`zMax ≤ lseVec z ∧ lseVec z ≤ zMax + Real.log K`**;
     - Temperature scaling (`β > 0`):
       **`zMax ≤ lseVec (fun i => β * z i) / β ∧ lseVec (fun i => β * z i) / β ≤ zMax + Real.log K / β`**!

3. **End-to-End Shift-Invariant `LayerNorm → unitProj → vecSoftplus` Block
   (`layernorm_unitproj_softplus_block`)**:
   - Composes `A19.layernorm_center_proj` with `A21.unitproj_vecsoftplus_block_envelope`.
   - For ANY `d ≥ 1`, depth `L : ℕ`, branch scaling `α : ℝ` (pos, zero, OR negative), and
     `x, y : EuclideanSpace ℝ (Fin d)` with `1 ≤ ‖centerVec x‖` and `1 ≤ ‖centerVec y‖`:
     - Exact constant-shift invariance under `x ↦ x + c • onesVec d`;
     - Global Lipschitz envelope: **`≤ (1 + |α|) ^ L * ‖x - y‖ ≤ exp (L * |α|) * ‖x - y‖`**!

4. **Concrete Quantitative Witnesses (`lse_tropical_block_a22_witness`)**:
   - `K = 4, z = (1, 2, 3, 5)`: `5 ≤ lseVec z ≤ 5 + log 4`, `β = 10` bound `5 + log 4 / 10`,
     exact shift `+10` equivariance/invariance;
   - `ℝ³` shift-invariant `LayerNorm → unitProj → vecSoftplus(L=2, α=1/2)` block bound **`9 / 4`**!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `LogSumExp` Shift Equivariance, `Softmax` Shift Invariance & `ℓ_∞` `1`-Lipschitzness -/

section LSEShift

/-- **A22 Theorem 1 (`LogSumExp` Shift Equivariance, `Softmax` Shift Invariance & `ℓ_∞` `1`-Lipschitzness)**:
Reusing `M22.lseVec` and `M22.smaxVec`, for ANY `K ≥ 1`, logits `z, w : Fin K → ℝ`, and `c, M : ℝ`:
1. `lseVec (fun i => z i + c) = lseVec z + c`;
2. `smaxVec (fun i => z i + c) = smaxVec z`;
3. `(∀ i, |z i - w i| ≤ M) → |lseVec z - lseVec w| ≤ M`! -/
theorem lse_shift_and_smax_invariance {K : ℕ} (hK : 1 ≤ K) :
    (∀ (z : Fin K → ℝ) (c : ℝ), lseVec (fun i => z i + c) = lseVec z + c) ∧
    (∀ (z : Fin K → ℝ) (c : ℝ), smaxVec (fun i => z i + c) = smaxVec z) ∧
    (∀ (z w : Fin K → ℝ) (M : ℝ), (∀ i, |z i - w i| ≤ M) → |lseVec z - lseVec w| ≤ M) := by
  have hne : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have hsum_pos : ∀ u : Fin K → ℝ, 0 < ∑ j : Fin K, Real.exp (u j) := fun u =>
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hshift : ∀ (z : Fin K → ℝ) (c : ℝ), lseVec (fun i => z i + c) = lseVec z + c := by
    intro z c; unfold lseVec
    have hfac : ∑ j : Fin K, Real.exp (z j + c) =
        (∑ j : Fin K, Real.exp (z j)) * Real.exp c := by
      simp_rw [Real.exp_add]; rw [← Finset.sum_mul]
    rw [hfac, Real.log_mul (hsum_pos z).ne' (Real.exp_pos c).ne', Real.log_exp]
  have hsmax : ∀ (z : Fin K → ℝ) (c : ℝ), smaxVec (fun i => z i + c) = smaxVec z := by
    intro z c; funext i; unfold smaxVec
    have hfac : ∑ j : Fin K, Real.exp (z j + c) =
        (∑ j : Fin K, Real.exp (z j)) * Real.exp c := by
      simp_rw [Real.exp_add]; rw [← Finset.sum_mul]
    rw [Real.exp_add, hfac]
    field_simp [(hsum_pos z).ne', (Real.exp_pos c).ne']
  have hmono : ∀ (u v : Fin K → ℝ) (M : ℝ), (∀ i, u i ≤ v i + M) → lseVec u ≤ lseVec v + M := by
    intro u v M hle
    rw [← hshift v M]
    unfold lseVec
    exact Real.log_le_log (hsum_pos u)
      (Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr (hle i))
  refine ⟨hshift, hsmax, ?_⟩
  intro z w M hbd
  have h1 : lseVec z ≤ lseVec w + M := hmono z w M fun i => by linarith [(abs_le.mp (hbd i)).2]
  have h2 : lseVec w ≤ lseVec z + M := hmono w z M fun i => by linarith [(abs_le.mp (hbd i)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end LSEShift

/-! ### 2. Tropical `Max` Sandwich & Inverse-Temperature `β` Convergence -/

section LSETropical

/-- **A22 Theorem 2 (Tropical `Max` Sandwich & Inverse-Temperature `β` Convergence)**:
Reusing `M22.lseVec`, for ANY `K ≥ 1`, logits `z : Fin K → ℝ`, and `zMax` with
`∀ i, z i ≤ zMax` and `∃ i₀, z i₀ = zMax`:
1. `zMax ≤ lseVec z ∧ lseVec z ≤ zMax + Real.log K`;
2. For ANY inverse temperature `β > 0`:
   `zMax ≤ lseVec (fun i => β * z i) / β ∧ lseVec (fun i => β * z i) / β ≤ zMax + Real.log K / β`! -/
theorem lse_max_sandwich {K : ℕ} (hK : 1 ≤ K) (z : Fin K → ℝ) (zMax : ℝ)
    (hle : ∀ i : Fin K, z i ≤ zMax) (heq : ∃ i₀ : Fin K, z i₀ = zMax) :
    (zMax ≤ lseVec z ∧ lseVec z ≤ zMax + Real.log K) ∧
    (∀ β : ℝ, 0 < β →
      zMax ≤ lseVec (fun i => β * z i) / β ∧
      lseVec (fun i => β * z i) / β ≤ zMax + Real.log K / β) := by
  have hbase : ∀ (u : Fin K → ℝ) (uMax : ℝ),
      (∀ i, u i ≤ uMax) → (∃ i₀, u i₀ = uMax) →
      uMax ≤ lseVec u ∧ lseVec u ≤ uMax + Real.log K := by
    intro u uMax hule ⟨i₀, hi₀⟩
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hne : Nonempty (Fin K) := ⟨i₀⟩
    have hsum_pos : 0 < ∑ j : Fin K, Real.exp (u j) :=
      Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
    have hlo : uMax ≤ lseVec u := by
      unfold lseVec
      have hs := Finset.single_le_sum (f := fun j : Fin K => Real.exp (u j))
        (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
      dsimp only at hs; rw [hi₀] at hs
      calc uMax = Real.log (Real.exp uMax) := (Real.log_exp uMax).symm
        _ ≤ Real.log (∑ j : Fin K, Real.exp (u j)) := Real.log_le_log (Real.exp_pos _) hs
    have hhi : lseVec u ≤ uMax + Real.log K := by
      unfold lseVec
      have hs : ∑ j : Fin K, Real.exp (u j) ≤ (K : ℝ) * Real.exp uMax := by
        calc ∑ j : Fin K, Real.exp (u j)
            ≤ ∑ _j : Fin K, Real.exp uMax := Finset.sum_le_sum fun j _ =>
              Real.exp_le_exp.mpr (hule j)
          _ = (K : ℝ) * Real.exp uMax := by simp [Finset.sum_const]
      calc Real.log (∑ j : Fin K, Real.exp (u j))
          ≤ Real.log ((K : ℝ) * Real.exp uMax) := Real.log_le_log hsum_pos hs
        _ = Real.log K + Real.log (Real.exp uMax) :=
            Real.log_mul hKpos.ne' (Real.exp_pos _).ne'
        _ = uMax + Real.log K := by rw [Real.log_exp]; ring
    exact ⟨hlo, hhi⟩
  refine ⟨hbase z zMax hle heq, ?_⟩
  intro β hβ
  rcases heq with ⟨i₀, hi₀⟩
  have hb := hbase (fun i => β * z i) (β * zMax)
    (fun i => mul_le_mul_of_nonneg_left (hle i) hβ.le)
    ⟨i₀, by dsimp only; rw [hi₀]⟩
  refine ⟨(le_div_iff₀ hβ).mpr (by linarith [hb.1]),
    (div_le_iff₀ hβ).mpr (by
      have : (zMax + Real.log K / β) * β = β * zMax + Real.log K := by field_simp [hβ.ne']
      linarith [hb.2])⟩

end LSETropical

/-! ### 3. End-to-End Shift-Invariant `LayerNorm → unitProj → vecSoftplus` Block -/

section FullBlock

/-- **A22 Theorem 3 (End-to-End Shift-Invariant `LayerNorm → unitProj → vecSoftplus` Block)**:
Composes `A19.layernorm_center_proj` with `A21.unitproj_vecsoftplus_block_envelope`:
For ANY `d ≥ 1`, depth `L : ℕ`, branch scaling `α : ℝ`, and `x, y ∈ EuclideanSpace ℝ (Fin d)`
with `1 ≤ ‖centerVec x‖` and `1 ≤ ‖centerVec y‖`:
1. Exact constant-shift invariance:
   `resChain α vecSoftplus L (unitProj (centerVec (x + c • onesVec d))) = resChain α vecSoftplus L (unitProj (centerVec x))`;
2. Global Lipschitz bound:
   **`‖block x - block y‖ ≤ (1 + |α|) ^ L * ‖x - y‖ ∧ ‖block x - block y‖ ≤ exp (L * |α|) * ‖x - y‖`**! -/
theorem layernorm_unitproj_softplus_block {d : ℕ} (hd : 1 ≤ d) (α : ℝ) (L : ℕ) :
    (∀ (x : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj (centerVec (x + c • onesVec d))) =
        resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj (centerVec x))) ∧
    (∀ x y : EuclideanSpace ℝ (Fin d), 1 ≤ ‖centerVec x‖ → 1 ≤ ‖centerVec y‖ →
      ‖resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj (centerVec x)) -
        resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj (centerVec y))‖ ≤
        (1 + |α|) ^ L * ‖x - y‖ ∧
      ‖resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj (centerVec x)) -
        resChain (fun _ => α) (fun _ => vecSoftplus) L (unitProj (centerVec y))‖ ≤
        Real.exp ((L : ℝ) * |α|) * ‖x - y‖) := by
  have hln := layernorm_center_proj hd
  refine ⟨fun x c => by rw [hln.2.1 x c], ?_⟩
  intro x y hx hy
  have hb := unitproj_vecsoftplus_block_envelope (d := d) α L hx hy
  have hlip := hln.2.2.2.2.2 x y
  have hpow : (0 : ℝ) ≤ (1 + |α|) ^ L := pow_nonneg (by linarith [abs_nonneg α]) L
  exact ⟨le_trans hb.1 (mul_le_mul_of_nonneg_left hlip hpow),
    le_trans hb.2 (mul_le_mul_of_nonneg_left hlip (Real.exp_pos _).le)⟩

end FullBlock

/-! ### 4. Concrete Quantitative Witnesses (`lse_tropical_block_a22_witness`) -/

section Witnesses

/-- **A22 Theorem 4 (Concrete Quantitative Witnesses — 120th Lean File Milestone!)**:
1. `K = 4, z = (1, 2, 3, 5)`: `5 ≤ lseVec z ≤ 5 + log 4`, `β = 10` bound `5 + log 4 / 10`,
   exact shift `+10` equivariance/invariance;
2. `ℝ³` shift-invariant `LayerNorm → unitProj → vecSoftplus(L=2, α=1/2)` block bound **`9 / 4`**! -/
theorem lse_tropical_block_a22_witness :
    (let z : Fin 4 → ℝ := ![1, 2, 3, 5]
     (5 ≤ lseVec z ∧ lseVec z ≤ 5 + Real.log 4) ∧
     (5 ≤ lseVec (fun i => 10 * z i) / 10 ∧
       lseVec (fun i => 10 * z i) / 10 ≤ 5 + Real.log 4 / 10) ∧
     lseVec (fun i => z i + 10) = lseVec z + 10 ∧
     smaxVec (fun i => z i + 10) = smaxVec z) ∧
    (∀ x y : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖centerVec x‖ → 1 ≤ ‖centerVec y‖ →
      ‖resChain (fun _ => (1 / 2 : ℝ)) (fun _ => vecSoftplus) 2 (unitProj (centerVec x)) -
        resChain (fun _ => (1 / 2 : ℝ)) (fun _ => vecSoftplus) 2 (unitProj (centerVec y))‖ ≤
        (9 / 4 : ℝ) * ‖x - y‖) := by
  refine ⟨?_, ?_⟩
  · intro z
    have hsw := lse_max_sandwich (K := 4) (by norm_num) z 5
      (fun i => by fin_cases i <;> norm_num [z])
      ⟨3, by simp [z]⟩
    have hsh := lse_shift_and_smax_invariance (K := 4) (by norm_num)
    exact ⟨by simpa using hsw.1, by simpa using hsw.2 10 (by norm_num),
      hsh.1 z 10, hsh.2.1 z 10⟩
  · intro x y hx hy
    have h := ((layernorm_unitproj_softplus_block (d := 3) (by norm_num) (1 / 2 : ℝ) 2).2 x y hx hy).1
    have hc : (1 + |(1 / 2 : ℝ)|) ^ 2 = 9 / 4 := by norm_num
    rwa [hc] at h

end Witnesses

end TheoryLab.NNSubRiemannian
