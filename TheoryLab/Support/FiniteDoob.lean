import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Finite-Product Hilbert-Space Martingales, Doob's `L²` Maximal Inequality & Discrete Grönwall

Pure-math support lemma (unnumbered, under `TheoryLab/Support/`) for finite-horizon
independent-step stochastic processes on `Fin K → α` under any probability law `ν : α → ℝ`
(`∀ a, 0 ≤ ν a`, `∑ a, ν a = 1`), including deterministic point-mass laws.

Exports:
1. `prodWeight`, `prodWeight_nonneg`, `sum_prodWeight_eq_one`
2. `PrefixMeas`, `martingale_sum_norm_sq` (exact orthogonality of martingale differences)
3. `martingale_tail_inner_eq_zero`, `finite_doob_l2_max`
   (`𝔼[(max_{m ≤ K} ‖M_m‖)²] ≤ 4 𝔼[‖M_K‖²]`)
4. `discrete_gronwall` (`u k ≤ A + B ∑_{j < k} u j ⇒ u k ≤ A * exp (B * k)`)
-/

open scoped BigOperators

namespace TheoryLab.Support.FiniteDoob

/-- Product probability weight on `Fin K → α`. -/
def prodWeight {α : Type*} (ν : α → ℝ) {K : ℕ} (ω : Fin K → α) : ℝ :=
  ∏ k : Fin K, ν (ω k)

lemma prodWeight_nonneg {α : Type*} {ν : α → ℝ} (hν0 : ∀ a, 0 ≤ ν a) {K : ℕ} (ω : Fin K → α) :
    0 ≤ prodWeight ν ω :=
  Finset.prod_nonneg fun k _ => hν0 (ω k)

lemma sum_prodWeight_eq_one {α : Type*} [Fintype α] {ν : α → ℝ}
    (hν1 : ∑ a : α, ν a = 1) (K : ℕ) :
    ∑ ω : Fin K → α, prodWeight ν ω = 1 := by
  have h := (Fintype.prod_sum (fun (_ : Fin K) (a : α) => ν a)).symm
  simpa [prodWeight, hν1] using h

/-- `f` depends only on the first `m` coordinates `0, 1, ..., m - 1` of `ω`. -/
def PrefixMeas {α β : Type*} {K : ℕ} (m : ℕ) (f : (Fin K → α) → β) : Prop :=
  ∀ ω ω' : Fin K → α, (∀ j : Fin K, j.val < m → ω j = ω' j) → f ω = f ω'

lemma PrefixMeas.mono {α β : Type*} {K : ℕ} {m₁ m₂ : ℕ} {f : (Fin K → α) → β}
    (hf : PrefixMeas m₁ f) (hle : m₁ ≤ m₂) : PrefixMeas m₂ f :=
  fun ω ω' h => hf ω ω' fun j hj => h j (lt_of_lt_of_le hj hle)

lemma PrefixMeas.update_eq {α β : Type*} [DecidableEq α] {K : ℕ} {m : ℕ} {f : (Fin K → α) → β}
    (hf : PrefixMeas m f) (ω : Fin K → α) (k : Fin K) (a : α) (hmk : m ≤ k.val) :
    f (Function.update ω k a) = f ω :=
  hf _ _ fun j hj => Function.update_of_ne (by intro h; subst h; omega) a ω

/-- Exact tower identity for product measures on `Fin K → α`: conditioning on all coordinates
other than `k`. -/
lemma sum_prodWeight_cond_update {α : Type*} [Fintype α] [DecidableEq α] {K : ℕ}
    (ν : α → ℝ) (hν1 : ∑ a : α, ν a = 1) (k : Fin K) (g : (Fin K → α) → ℝ) :
    ∑ ω : Fin K → α, prodWeight ν ω * g ω =
      ∑ ω : Fin K → α, prodWeight ν ω * (∑ a : α, ν a * g (Function.update ω k a)) := by
  let e : (α × ({j : Fin K // j ≠ k} → α)) ≃ (Fin K → α) :=
    { toFun := fun p j => if hj : j = k then p.1 else p.2 ⟨j, hj⟩
      invFun := fun ω => (ω k, fun j => ω j.1)
      left_inv := fun ⟨a, τ⟩ => by
        ext
        · simp
        · rename_i j; simp [j.2]
      right_inv := fun ω => by
        funext j
        by_cases hj : j = k <;> simp [hj] }
  have hweight : ∀ (a : α) (τ : {j : Fin K // j ≠ k} → α),
      prodWeight ν (e (a, τ)) = ν a * ∏ j : {j : Fin K // j ≠ k}, ν (τ j) := by
    intro a τ
    unfold prodWeight
    rw [← Finset.mul_prod_erase Finset.univ (fun j => ν (e (a, τ) j)) (Finset.mem_univ k)]
    congr 1
    · simp [e]
    · rw [← Finset.prod_coe_sort (Finset.univ.erase k)]
      refine Fintype.prod_equiv
        { toFun := fun j => ⟨j.1, Finset.ne_of_mem_erase j.2⟩
          invFun := fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ (fun j => ?_)
      simp [e, Finset.ne_of_mem_erase j.2]
  have hupd : ∀ (b a : α) (τ : {j : Fin K // j ≠ k} → α),
      Function.update (e (b, τ)) k a = e (a, τ) := by
    intro b a τ
    funext j
    by_cases hj : j = k
    · subst hj; simp [e]
    · simp [e, hj]
  rw [← e.sum_comp, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hRHS :
      ∑ b : α, ∑ τ : {j : Fin K // j ≠ k} → α,
          prodWeight ν (e (b, τ)) * (∑ a : α, ν a * g (Function.update (e (b, τ)) k a)) =
        ∑ b : α, ν b * ∑ τ : {j : Fin K // j ≠ k} → α,
          (∏ j : {j : Fin K // j ≠ k}, ν (τ j)) * (∑ a : α, ν a * g (e (a, τ))) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hweight b τ, mul_assoc]
    congr 2
    exact Finset.sum_congr rfl fun a _ => by rw [hupd b a τ]
  rw [hRHS, ← Finset.sum_mul, hν1, one_mul]
  have hLHS :
      ∑ a : α, ∑ τ : {j : Fin K // j ≠ k} → α, prodWeight ν (e (a, τ)) * g (e (a, τ)) =
        ∑ τ : {j : Fin K // j ≠ k} → α,
          (∏ j : {j : Fin K // j ≠ k}, ν (τ j)) * (∑ a : α, ν a * g (e (a, τ))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hweight a τ]; ring
  rw [hLHS]

/-- A real inner-product-space martingale difference sequence on `Fin K → α`. -/
structure IsMartDiff {α E : Type*} [Fintype α] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    (ν : α → ℝ) (ξ : Fin K → (Fin K → α) → E) : Prop where
  adapted : ∀ k : Fin K, PrefixMeas (k.val + 1) (ξ k)
  zero_mean : ∀ (k : Fin K) (ω : Fin K → α), ∑ a : α, ν a • ξ k (Function.update ω k a) = 0

/-- Partial sum `M_m(ω) = ∑_{j < m} ξ_j(ω)` for `m : ℕ` (`0 ≤ m ≤ K`). -/
def martSum {α E : Type*} [AddCommMonoid E] {K : ℕ}
    (ξ : Fin K → (Fin K → α) → E) (m : ℕ) (ω : Fin K → α) : E :=
  ∑ k : Fin K, if k.val < m then ξ k ω else 0

lemma martSum_zero {α E : Type*} [AddCommMonoid E] {K : ℕ}
    (ξ : Fin K → (Fin K → α) → E) (ω : Fin K → α) :
    martSum ξ 0 ω = 0 := by
  simp [martSum]

lemma martSum_succ {α E : Type*} [AddCommMonoid E] {K : ℕ}
    (ξ : Fin K → (Fin K → α) → E) (k : Fin K) (ω : Fin K → α) :
    martSum ξ (k.val + 1) ω = martSum ξ k.val ω + ξ k ω := by
  unfold martSum
  have hdiff : ∀ j : Fin K,
      (if j.val < k.val + 1 then ξ j ω else 0) =
        (if j.val < k.val then ξ j ω else 0) + (if j = k then ξ j ω else 0) := by
    intro j
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
      by_cases hlt : j.val < k.val
      · have : j.val < k.val + 1 := by omega
        simp [hlt, this, hjk]
      · have : ¬ j.val < k.val + 1 := by omega
        simp [hlt, this, hjk]
  simp_rw [hdiff]
  simp [Finset.sum_add_distrib]

lemma martSum_prefixMeas {α E : Type*} [AddCommMonoid E] {K : ℕ}
    {ξ : Fin K → (Fin K → α) → E} (had : ∀ k : Fin K, PrefixMeas (k.val + 1) (ξ k)) (m : ℕ) :
    PrefixMeas m (martSum ξ m) := by
  intro ω ω' h
  unfold martSum
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hkm : k.val < m
  · simp only [hkm, ↓reduceIte]
    exact had k ω ω' fun j hj => h j (by omega)
  · simp [hkm]

/-- Orthogonality of any `PrefixMeas k.val` random vector against `ξ k`. -/
lemma expect_inner_prefix_martDiff_eq_zero {α E : Type*} [Fintype α] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    {ν : α → ℝ} (hν1 : ∑ a : α, ν a = 1)
    {ξ : Fin K → (Fin K → α) → E} (hM : IsMartDiff ν ξ)
    (k : Fin K) {Z : (Fin K → α) → E} (hZ : PrefixMeas k.val Z) :
    ∑ ω : Fin K → α, prodWeight ν ω * inner ℝ (Z ω) (ξ k ω) = 0 := by
  rw [sum_prodWeight_cond_update ν hν1 k]
  refine Finset.sum_eq_zero fun ω _ => ?_
  have hinner :
      ∑ a : α, ν a * inner ℝ (Z (Function.update ω k a)) (ξ k (Function.update ω k a)) = 0 := by
    have h1 : ∀ a : α, Z (Function.update ω k a) = Z ω :=
      fun a => hZ.update_eq ω k a le_rfl
    simp_rw [h1, ← real_inner_smul_right, ← inner_sum, hM.zero_mean k ω, inner_zero_right]
  rw [hinner, mul_zero]

/-- Tail orthogonality: for any `PrefixMeas m` vector `Z`, `𝔼[⟪Z, M_K - M_m⟫] = 0`. -/
lemma expect_inner_prefix_tail_eq_zero {α E : Type*} [Fintype α] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    {ν : α → ℝ} (hν1 : ∑ a : α, ν a = 1)
    {ξ : Fin K → (Fin K → α) → E} (hM : IsMartDiff ν ξ)
    (m : ℕ) {Z : (Fin K → α) → E} (hZ : PrefixMeas m Z) :
    ∑ ω : Fin K → α, prodWeight ν ω * inner ℝ (Z ω) (martSum ξ K ω - martSum ξ m ω) = 0 := by
  have hdiff : ∀ ω, martSum ξ K ω - martSum ξ m ω =
      ∑ k : Fin K, if m ≤ k.val then ξ k ω else 0 := by
    intro ω
    unfold martSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k.val < K := k.isLt
    by_cases hmk : m ≤ k.val
    · have : ¬ k.val < m := by omega
      simp [hk, hmk, this]
    · have : k.val < m := by omega
      simp [hk, hmk, this]
  simp_rw [hdiff, inner_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hmk : m ≤ k.val
  · simp only [hmk, ↓reduceIte]
    exact expect_inner_prefix_martDiff_eq_zero hν1 hM k (hZ.mono hmk)
  · simp [hmk]

/-- Exact martingale `L²` isometry: `𝔼[‖M_K‖²] = ∑_{k} 𝔼[‖ξ_k‖²]`. -/
theorem martingale_sum_norm_sq {α E : Type*} [Fintype α] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    {ν : α → ℝ} (hν1 : ∑ a : α, ν a = 1)
    {ξ : Fin K → (Fin K → α) → E} (hM : IsMartDiff ν ξ) :
    ∑ ω : Fin K → α, prodWeight ν ω * ‖martSum ξ K ω‖ ^ 2 =
      ∑ k : Fin K, ∑ ω : Fin K → α, prodWeight ν ω * ‖ξ k ω‖ ^ 2 := by
  have hstep : ∀ m : ℕ, m ≤ K →
      ∑ ω : Fin K → α, prodWeight ν ω * ‖martSum ξ m ω‖ ^ 2 =
        ∑ k : Fin K, if k.val < m then ∑ ω : Fin K → α, prodWeight ν ω * ‖ξ k ω‖ ^ 2 else 0 := by
    intro m
    induction m with
    | zero => intro _; simp [martSum_zero]
    | succ m ih =>
      intro hm
      let km : Fin K := ⟨m, by omega⟩
      have hsplit : ∀ ω, ‖martSum ξ (m + 1) ω‖ ^ 2 =
          ‖martSum ξ m ω‖ ^ 2 + 2 * inner ℝ (martSum ξ m ω) (ξ km ω) + ‖ξ km ω‖ ^ 2 := by
        intro ω
        have heq : martSum ξ (m + 1) ω = martSum ξ m ω + ξ km ω := martSum_succ ξ km ω
        rw [heq, norm_add_sq_real]
      have horth : ∑ ω : Fin K → α, prodWeight ν ω * inner ℝ (martSum ξ m ω) (ξ km ω) = 0 :=
        expect_inner_prefix_martDiff_eq_zero hν1 hM km (martSum_prefixMeas hM.adapted m)
      have hLHS :
          ∑ ω : Fin K → α, prodWeight ν ω * ‖martSum ξ (m + 1) ω‖ ^ 2 =
            ∑ ω : Fin K → α, prodWeight ν ω * ‖martSum ξ m ω‖ ^ 2 +
              ∑ ω : Fin K → α, prodWeight ν ω * ‖ξ km ω‖ ^ 2 := by
        have hrew : ∀ ω, prodWeight ν ω * ‖martSum ξ (m + 1) ω‖ ^ 2 =
            prodWeight ν ω * ‖martSum ξ m ω‖ ^ 2 +
              2 * (prodWeight ν ω * inner ℝ (martSum ξ m ω) (ξ km ω)) +
              prodWeight ν ω * ‖ξ km ω‖ ^ 2 := fun ω => by rw [hsplit ω]; ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
      rw [hLHS, ih (by omega)]
      have hRHS : ∀ k : Fin K,
          (if k.val < m + 1 then ∑ ω : Fin K → α, prodWeight ν ω * ‖ξ k ω‖ ^ 2 else 0) =
            (if k.val < m then ∑ ω : Fin K → α, prodWeight ν ω * ‖ξ k ω‖ ^ 2 else 0) +
              (if k = km then ∑ ω : Fin K → α, prodWeight ν ω * ‖ξ k ω‖ ^ 2 else 0) := by
        intro k
        by_cases hk : k = km
        · subst hk; simp [km]
        · have hne : k.val ≠ m := fun h => hk (Fin.ext h)
          by_cases hlt : k.val < m
          · have : k.val < m + 1 := by omega
            simp [hlt, this, hk]
          · have : ¬ k.val < m + 1 := by omega
            simp [hlt, this, hk]
      simp_rw [hRHS]
      simp [Finset.sum_add_distrib]
  simpa [Fin.is_lt] using hstep K le_rfl

/-- Running maximum `M*_K(ω) = max_{0 ≤ m ≤ K} ‖M_m(ω)‖`. -/
noncomputable def martMaxNorm {α E : Type*} [NormedAddCommGroup E] {K : ℕ}
    (ξ : Fin K → (Fin K → α) → E) (ω : Fin K → α) : ℝ :=
  (Finset.range (K + 1)).sup' (by simp) fun m => ‖martSum ξ m ω‖

lemma norm_martSum_le_martMaxNorm {α E : Type*} [NormedAddCommGroup E] {K : ℕ}
    (ξ : Fin K → (Fin K → α) → E) {m : ℕ} (hm : m ≤ K) (ω : Fin K → α) :
    ‖martSum ξ m ω‖ ≤ martMaxNorm ξ ω :=
  Finset.le_sup' (f := fun j => ‖martSum ξ j ω‖) (Finset.mem_range.mpr (by omega))

lemma martMaxNorm_nonneg {α E : Type*} [NormedAddCommGroup E] {K : ℕ}
    (ξ : Fin K → (Fin K → α) → E) (ω : Fin K → α) :
    0 ≤ martMaxNorm ξ ω :=
  le_trans (norm_nonneg _) (norm_martSum_le_martMaxNorm ξ (Nat.zero_le K) ω)

/-- Weak Doob maximal inequality for Hilbert-space martingales on `Fin K → α`:
`t * ℙ(M*_K ≥ t) ≤ 𝔼[‖M_K‖ · 1_{M*_K ≥ t}]` for all `t > 0`. -/
lemma finite_doob_weak_max {α E : Type*} [Fintype α] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    {ν : α → ℝ} (hν0 : ∀ a, 0 ≤ ν a) (hν1 : ∑ a : α, ν a = 1)
    {ξ : Fin K → (Fin K → α) → E} (hM : IsMartDiff ν ξ)
    {t : ℝ} (ht : 0 < t) :
    t * ∑ ω : Fin K → α, (if t ≤ martMaxNorm ξ ω then prodWeight ν ω else 0) ≤
      ∑ ω : Fin K → α, (if t ≤ martMaxNorm ξ ω then prodWeight ν ω * ‖martSum ξ K ω‖ else 0) := by
  classical
  let firstHit (m : ℕ) (ω : Fin K → α) : Prop :=
    t ≤ ‖martSum ξ m ω‖ ∧ ∀ j < m, ‖martSum ξ j ω‖ < t
  haveI : ∀ m ω, Decidable (firstHit m ω) := fun m ω => by unfold firstHit; infer_instance
  have hhit_meas : ∀ m : ℕ, PrefixMeas m (fun ω => firstHit m ω) := by
    intro m ω ω' h
    have heq_j : ∀ j ≤ m, martSum ξ j ω = martSum ξ j ω' := fun j hj =>
      martSum_prefixMeas hM.adapted j ω ω' fun i hi => h i (by omega)
    simp only [firstHit, heq_j m le_rfl]
    refine propext ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun j hj => ?_⟩⟩
    · rw [← heq_j j hj.le]; exact h2 j hj
    · rw [heq_j j hj.le]; exact h2 j hj
  -- Step 1: On each `firstHit m`, unit-vector test `Z_m = (‖M_m‖⁻¹ • M_m) * 1_{firstHit m}` gives
  -- `𝔼[1_{firstHit m} ‖M_m‖] ≤ 𝔼[1_{firstHit m} ‖M_K‖]`.
  have hslice : ∀ m : ℕ,
      ∑ ω : Fin K → α, (if firstHit m ω then prodWeight ν ω * t else 0) ≤
        ∑ ω : Fin K → α, (if firstHit m ω then prodWeight ν ω * ‖martSum ξ K ω‖ else 0) := by
    intro m
    let Z : (Fin K → α) → E := fun ω =>
      if firstHit m ω then (‖martSum ξ m ω‖⁻¹) • martSum ξ m ω else 0
    have hZ : PrefixMeas m Z := by
      intro ω ω' h
      have hfm : firstHit m ω = firstHit m ω' := hhit_meas m ω ω' h
      have hMm : martSum ξ m ω = martSum ξ m ω' := martSum_prefixMeas hM.adapted m ω ω' h
      simp only [Z, hfm, hMm]
    have horth := expect_inner_prefix_tail_eq_zero hν1 hM m hZ
    have hLHS_eq :
        ∑ ω : Fin K → α, prodWeight ν ω * inner ℝ (Z ω) (martSum ξ m ω) =
          ∑ ω : Fin K → α, prodWeight ν ω * inner ℝ (Z ω) (martSum ξ K ω) := by
      have h0 : ∑ ω : Fin K → α, prodWeight ν ω * inner ℝ (Z ω) (martSum ξ K ω) -
          ∑ ω : Fin K → α, prodWeight ν ω * inner ℝ (Z ω) (martSum ξ m ω) = 0 := by
        rw [← Finset.sum_sub_distrib]
        have : ∀ ω, prodWeight ν ω * inner ℝ (Z ω) (martSum ξ K ω) -
            prodWeight ν ω * inner ℝ (Z ω) (martSum ξ m ω) =
            prodWeight ν ω * inner ℝ (Z ω) (martSum ξ K ω - martSum ξ m ω) := by
          intro ω; rw [inner_sub_right]; ring
        simp_rw [this]
        exact horth
      linarith
    calc ∑ ω : Fin K → α, (if firstHit m ω then prodWeight ν ω * t else 0)
        ≤ ∑ ω : Fin K → α, prodWeight ν ω * inner ℝ (Z ω) (martSum ξ m ω) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          by_cases hfm : firstHit m ω
          · simp only [hfm, ↓reduceIte, Z, real_inner_smul_left, real_inner_self_eq_norm_sq]
            have hge : t ≤ ‖martSum ξ m ω‖ := hfm.1
            have hpos : 0 < ‖martSum ξ m ω‖ := lt_of_lt_of_le ht hge
            have hsimp : ‖martSum ξ m ω‖⁻¹ * ‖martSum ξ m ω‖ ^ 2 = ‖martSum ξ m ω‖ := by
              field_simp [hpos.ne']
            rw [hsimp]
            exact mul_le_mul_of_nonneg_left hge (prodWeight_nonneg hν0 ω)
          · simp [hfm, Z]
      _ = ∑ ω : Fin K → α, prodWeight ν ω * inner ℝ (Z ω) (martSum ξ K ω) := hLHS_eq
      _ ≤ ∑ ω : Fin K → α, (if firstHit m ω then prodWeight ν ω * ‖martSum ξ K ω‖ else 0) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          by_cases hfm : firstHit m ω
          · simp only [hfm, ↓reduceIte, Z, real_inner_smul_left]
            have hpos : 0 < ‖martSum ξ m ω‖ := lt_of_lt_of_le ht hfm.1
            have hcs : inner ℝ (martSum ξ m ω) (martSum ξ K ω) ≤
                ‖martSum ξ m ω‖ * ‖martSum ξ K ω‖ := real_inner_le_norm _ _
            have hbound : ‖martSum ξ m ω‖⁻¹ * inner ℝ (martSum ξ m ω) (martSum ξ K ω) ≤
                ‖martSum ξ K ω‖ := by
              have h1 := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hpos.le)
              have h2 : ‖martSum ξ m ω‖⁻¹ * (‖martSum ξ m ω‖ * ‖martSum ξ K ω‖) =
                  ‖martSum ξ K ω‖ := by field_simp [hpos.ne']
              linarith
            exact mul_le_mul_of_nonneg_left hbound (prodWeight_nonneg hν0 ω)
          · simp [hfm, Z]
  -- Step 2: `t ≤ martMaxNorm ξ ω ↔ ∃! m ∈ range (K + 1), firstHit m ω`.
  have hpart : ∀ (ω : Fin K → α) (c : ℝ),
      (if t ≤ martMaxNorm ξ ω then c else 0) =
        ∑ m ∈ Finset.range (K + 1), if firstHit m ω then c else 0 := by
    intro ω c
    by_cases hge : t ≤ martMaxNorm ξ ω
    · simp only [hge, ↓reduceIte]
      have hex : ∃ m : ℕ, m < K + 1 ∧ t ≤ ‖martSum ξ m ω‖ := by
        obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup'
          (s := Finset.range (K + 1)) (by simp) (f := fun m => ‖martSum ξ m ω‖)
        exact ⟨m, Finset.mem_range.mp hm, hmeq ▸ hge⟩
      let m₀ := Nat.find hex
      have hm₀_mem : m₀ ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.find_spec hex).1
      have huniq : ∀ m ∈ Finset.range (K + 1), firstHit m ω ↔ m = m₀ := by
        intro m hm
        have hm_lt : m < K + 1 := Finset.mem_range.mp hm
        constructor
        · intro ⟨hm1, hm2⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmin := Nat.find_min hex hlt
            push_neg at hmin
            linarith [hmin (by omega)]
          · linarith [hm2 m₀ hgt, (Nat.find_spec hex).2]
        · rintro rfl
          refine ⟨(Nat.find_spec hex).2, fun j hj => ?_⟩
          have hmin := Nat.find_min hex hj
          push_neg at hmin
          exact hmin (by have := (Nat.find_spec hex).1; omega)
      calc c = ∑ m ∈ Finset.range (K + 1), if m = m₀ then c else 0 := by simp [hm₀_mem]
        _ = ∑ m ∈ Finset.range (K + 1), if firstHit m ω then c else 0 := by
            refine Finset.sum_congr rfl fun m hm => by simp [huniq m hm]
    · simp only [hge, ↓reduceIte]
      refine (Finset.sum_eq_zero fun m hm => ?_).symm
      have hnot : ¬ firstHit m ω := fun ⟨h1, _⟩ => hge (le_trans h1
        (norm_martSum_le_martMaxNorm ξ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) ω))
      simp [hnot]
  have hLHS :
      t * ∑ ω : Fin K → α, (if t ≤ martMaxNorm ξ ω then prodWeight ν ω else 0) =
        ∑ m ∈ Finset.range (K + 1),
          ∑ ω : Fin K → α, (if firstHit m ω then prodWeight ν ω * t else 0) := by
    rw [Finset.mul_sum]
    have hrew : ∀ ω, t * (if t ≤ martMaxNorm ξ ω then prodWeight ν ω else 0) =
        if t ≤ martMaxNorm ξ ω then prodWeight ν ω * t else 0 := fun ω => by split_ifs <;> ring
    simp_rw [hrew, hpart _ (prodWeight ν _ * t)]
    exact Finset.sum_comm
  have hRHS :
      ∑ ω : Fin K → α, (if t ≤ martMaxNorm ξ ω then prodWeight ν ω * ‖martSum ξ K ω‖ else 0) =
        ∑ m ∈ Finset.range (K + 1),
          ∑ ω : Fin K → α, (if firstHit m ω then prodWeight ν ω * ‖martSum ξ K ω‖ else 0) := by
    simp_rw [hpart _ (prodWeight ν _ * ‖martSum ξ K _‖)]
    exact Finset.sum_comm
  rw [hLHS, hRHS]
  exact Finset.sum_le_sum fun m _ => hslice m

/-- **Discrete Hilbert-Space Doob's `L²` Maximal Inequality** on any finite product space:
`𝔼[(max_{0 ≤ m ≤ K} ‖M_m‖)²] ≤ 4 𝔼[‖M_K‖²]`. -/
theorem finite_doob_l2_max {α E : Type*} [Fintype α] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    {ν : α → ℝ} (hν0 : ∀ a, 0 ≤ ν a) (hν1 : ∑ a : α, ν a = 1)
    {ξ : Fin K → (Fin K → α) → E} (hM : IsMartDiff ν ξ) :
    ∑ ω : Fin K → α, prodWeight ν ω * (martMaxNorm ξ ω) ^ 2 ≤
      4 * ∑ ω : Fin K → α, prodWeight ν ω * ‖martSum ξ K ω‖ ^ 2 := by
  classical
  -- Sort the distinct positive values of `martMaxNorm ξ` as `0 < l[0] < l[1] < ... < l[r-1]`.
  let vals : Finset ℝ := (Finset.univ.image (martMaxNorm ξ)).filter (0 < ·)
  let l : List ℝ := vals.sort (· ≤ ·)
  let EM2 := ∑ ω : Fin K → α, prodWeight ν ω * (martMaxNorm ξ ω) ^ 2
  let EK2 := ∑ ω : Fin K → α, prodWeight ν ω * ‖martSum ξ K ω‖ ^ 2
  have hmain_tel : ∀ (L : List ℝ) (p : ℝ), 0 ≤ p → (∀ y ∈ L, p < y) → L.Pairwise (· < ·) →
      ∀ x : ℝ, (x = p ∨ x ∈ L) →
        x ^ 2 - p ^ 2 ≤
          2 * ∑ i : Fin L.length,
            (if L[i] ≤ x then
              L[i] * (L[i] - if h0 : i.val = 0 then p else L[i.val - 1]'(by omega))
            else 0) := by
    intro L
    induction L with
    | nil =>
      intro p _ _ _ x hx
      rcases hx with rfl | hmem
      · simp
      · simp at hmem
    | cons a rest ih =>
      intro p hp hgt hpw x hx
      rw [List.pairwise_cons] at hpw
      rcases hx with rfl | hmem
      · have hzero : ∀ i : Fin (a :: rest).length, ¬ (a :: rest)[i] ≤ x := by
          intro i
          have hmem' : (a :: rest)[i] ∈ a :: rest := List.getElem_mem _
          linarith [hgt _ hmem']
        have hs0 : (∑ i : Fin (a :: rest).length,
            if (a :: rest)[i] ≤ x then
              (a :: rest)[i] * ((a :: rest)[i] -
                if h0 : i.val = 0 then x else (a :: rest)[i.val - 1]'(by omega))
            else 0) = 0 := Finset.sum_eq_zero fun i _ => if_neg (hzero i)
        rw [hs0]; simp
      · have ha_gt : p < a := hgt a (by simp)
        have ha_le_x : a ≤ x := by
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact le_rfl
          · exact (hpw.1 x hrest).le
        have hstep : a ^ 2 - p ^ 2 ≤ 2 * (a * (a - p)) := by nlinarith
        have hrest_ih : x ^ 2 - a ^ 2 ≤
            2 * ∑ j : Fin rest.length,
              (if rest[j] ≤ x then
                rest[j] * (rest[j] - if h0 : j.val = 0 then a else rest[j.val - 1]'(by omega))
              else 0) := by
          refine ih a (by linarith) hpw.1 hpw.2 x ?_
          rcases List.mem_cons.mp hmem with rfl | hr
          · exact Or.inl rfl
          · exact Or.inr hr
        have hsplit_sum :
            ∑ i : Fin (a :: rest).length,
                (if (a :: rest)[i] ≤ x then
                  (a :: rest)[i] * ((a :: rest)[i] -
                    if h0 : i.val = 0 then p else (a :: rest)[i.val - 1]'(by omega))
                else 0) =
              a * (a - p) +
                ∑ j : Fin rest.length,
                  (if rest[j] ≤ x then
                    rest[j] * (rest[j] - if h0 : j.val = 0 then a else rest[j.val - 1]'(by omega))
                  else 0) := by
          let f : Fin (rest.length + 1) → ℝ := fun i =>
            if (a :: rest)[i.val]'(by simp) ≤ x then
              (a :: rest)[i.val]'(by simp) *
                ((a :: rest)[i.val]'(by simp) -
                  if h0 : i.val = 0 then p else (a :: rest)[i.val - 1]'(by have := i.isLt; simp; omega))
            else 0
          change ∑ i : Fin (rest.length + 1), f i = _
          rw [Fin.sum_univ_succ]
          congr 1
          · simp [f, ha_le_x]
          · refine Finset.sum_congr rfl fun j _ => ?_
            cases j with
            | mk jv hj =>
              cases jv with
              | zero => simp [f]
              | succ jv' => simp [f]
        rw [hsplit_sum]
        linarith
  have hmain_eq : ∀ (L : List ℝ) (p : ℝ), 0 ≤ p → (∀ y ∈ L, p < y) → L.Pairwise (· < ·) →
      ∀ x : ℝ, (x = p ∨ x ∈ L) →
        ∑ i : Fin L.length,
            (if L[i] ≤ x then
              L[i] - (if h0 : i.val = 0 then p else L[i.val - 1]'(by omega))
            else 0) = x - p := by
    intro L
    induction L with
    | nil =>
      intro p _ _ _ x hx
      rcases hx with rfl | hm
      · simp
      · simp at hm
    | cons a rest ih =>
      intro p hp hgt hpw x hx
      rw [List.pairwise_cons] at hpw
      rcases hx with rfl | hmem
      · have hzero : ∀ i : Fin (a :: rest).length, ¬ (a :: rest)[i] ≤ x := by
          intro i
          have hmem' : (a :: rest)[i] ∈ a :: rest := List.getElem_mem _
          linarith [hgt _ hmem']
        have hs0 : (∑ i : Fin (a :: rest).length,
            if (a :: rest)[i] ≤ x then
              (a :: rest)[i] - (if h0 : i.val = 0 then x else (a :: rest)[i.val - 1]'(by omega))
            else 0) = 0 := Finset.sum_eq_zero fun i _ => if_neg (hzero i)
        rw [hs0]; ring
      · have ha_le_x : a ≤ x := by
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact le_rfl
          · exact (hpw.1 x hrest).le
        have ha_gt : p < a := hgt a (by simp)
        let f : Fin (rest.length + 1) → ℝ := fun i =>
          if (a :: rest)[i.val]'(by simp) ≤ x then
            (a :: rest)[i.val]'(by simp) -
              (if h0 : i.val = 0 then p else (a :: rest)[i.val - 1]'(by have := i.isLt; simp; omega))
          else 0
        change ∑ i : Fin (rest.length + 1), f i = x - p
        rw [Fin.sum_univ_succ]
        have htail : ∑ j : Fin rest.length, f j.succ = x - a := by
          have heq : ∑ j : Fin rest.length, f j.succ =
              ∑ j : Fin rest.length,
                (if rest[j] ≤ x then
                  rest[j] - (if h0 : j.val = 0 then a else rest[j.val - 1]'(by omega))
                else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            cases j with
            | mk jv hj =>
              cases jv with
              | zero => simp [f]
              | succ jv' => simp [f]
          rw [heq]
          exact ih a (by linarith) hpw.1 hpw.2 x
            (by rcases List.mem_cons.mp hmem with rfl | hr; exact Or.inl rfl; exact Or.inr hr)
        rw [htail]
        simp [f, ha_le_x]
  have hl_pw : l.Pairwise (· < ·) := by
    have hle : l.Pairwise (· ≤ ·) := vals.pairwise_sort (· ≤ ·)
    have hnd : l.Nodup := vals.sort_nodup (· ≤ ·)
    exact (List.Pairwise.and hle hnd).imp fun h => lt_of_le_of_ne h.1 h.2
  have hl_pos : ∀ y ∈ l, (0 : ℝ) < y := by
    intro y hy
    exact (Finset.mem_filter.mp ((vals.mem_sort (· ≤ ·)).mp hy)).2
  have hmem_l : ∀ ω : Fin K → α, martMaxNorm ξ ω = 0 ∨ martMaxNorm ξ ω ∈ l := by
    intro ω
    by_cases h0 : martMaxNorm ξ ω = 0
    · exact Or.inl h0
    · refine Or.inr ((vals.mem_sort (· ≤ ·)).mpr ?_)
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ω),
        lt_of_le_of_ne (martMaxNorm_nonneg ξ ω) (Ne.symm h0)⟩
  let Δ (i : Fin l.length) : ℝ := l[i] - if h0 : i.val = 0 then 0 else l[i.val - 1]'(by omega)
  have hΔ_nn : ∀ i : Fin l.length, 0 ≤ Δ i := by
    intro i
    dsimp only [Δ]
    split_ifs with h0
    · linarith [hl_pos l[i] (List.getElem_mem _)]
    · have hlt := List.pairwise_iff_getElem.mp hl_pw (i.val - 1) i.val (by omega) i.isLt (by omega)
      change 0 ≤ l[i.val] - l[i.val - 1]
      linarith
  have hcs_bound : EM2 ≤ 2 * ∑ ω : Fin K → α, prodWeight ν ω * (‖martSum ξ K ω‖ * martMaxNorm ξ ω) := by
    calc EM2
        = ∑ ω : Fin K → α, prodWeight ν ω * ((martMaxNorm ξ ω) ^ 2 - 0 ^ 2) := by simp [EM2]
      _ ≤ ∑ ω : Fin K → α, prodWeight ν ω *
            (2 * ∑ i : Fin l.length, if l[i] ≤ martMaxNorm ξ ω then l[i] * Δ i else 0) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (hmain_tel l 0 le_rfl hl_pos hl_pw _ (hmem_l ω))
              (prodWeight_nonneg hν0 ω)
      _ = 2 * ∑ i : Fin l.length, Δ i *
            (l[i] * ∑ ω : Fin K → α, if l[i] ≤ martMaxNorm ξ ω then prodWeight ν ω else 0) := by
          have h1 : ∀ ω, prodWeight ν ω *
              (2 * ∑ i : Fin l.length, if l[i] ≤ martMaxNorm ξ ω then l[i] * Δ i else 0) =
              2 * ∑ i : Fin l.length,
                if l[i] ≤ martMaxNorm ξ ω then prodWeight ν ω * (l[i] * Δ i) else 0 := by
            intro ω; rw [mul_left_comm, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      _ ≤ 2 * ∑ i : Fin l.length, Δ i *
            ∑ ω : Fin K → α, if l[i] ≤ martMaxNorm ξ ω then prodWeight ν ω * ‖martSum ξ K ω‖ else 0 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_left
            (finite_doob_weak_max hν0 hν1 hM (hl_pos l[i] (List.getElem_mem _))) (hΔ_nn i)
      _ = 2 * ∑ ω : Fin K → α, prodWeight ν ω *
            (‖martSum ξ K ω‖ * ∑ i : Fin l.length, if l[i] ≤ martMaxNorm ξ ω then Δ i else 0) := by
          congr 1
          have hrew : ∀ i : Fin l.length, Δ i *
              ∑ ω : Fin K → α, (if l[i] ≤ martMaxNorm ξ ω then prodWeight ν ω * ‖martSum ξ K ω‖ else 0) =
              ∑ ω : Fin K → α, if l[i] ≤ martMaxNorm ξ ω then prodWeight ν ω * (‖martSum ξ K ω‖ * Δ i) else 0 := by
            intro i; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
          simp_rw [hrew]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      _ = 2 * ∑ ω : Fin K → α, prodWeight ν ω * (‖martSum ξ K ω‖ * martMaxNorm ξ ω) := by
          congr 1
          refine Finset.sum_congr rfl fun ω _ => ?_
          have heq := hmain_eq l 0 le_rfl hl_pos hl_pw _ (hmem_l ω)
          rw [show (∑ i : Fin l.length, if l[i] ≤ martMaxNorm ξ ω then Δ i else 0) = martMaxNorm ξ ω by
            simpa [Δ] using heq]
  have hamgm :
      2 * ∑ ω : Fin K → α, prodWeight ν ω * (‖martSum ξ K ω‖ * martMaxNorm ξ ω) ≤
        (1 / 2 : ℝ) * EM2 + 2 * EK2 := by
    have hpt : ∀ ω : Fin K → α,
        2 * (prodWeight ν ω * (‖martSum ξ K ω‖ * martMaxNorm ξ ω)) ≤
          (1 / 2 : ℝ) * (prodWeight ν ω * (martMaxNorm ξ ω) ^ 2) +
            2 * (prodWeight ν ω * ‖martSum ξ K ω‖ ^ 2) := by
      intro ω
      have hw := prodWeight_nonneg hν0 ω
      have hsq : 0 ≤ (martMaxNorm ξ ω - 2 * ‖martSum ξ K ω‖) ^ 2 := sq_nonneg _
      nlinarith
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ω _ => hpt ω
  change EM2 ≤ 4 * EK2
  linarith

/-- Finite-horizon discrete Grönwall inequality: if `u k ≤ A + B ∑_{j < k} u j` for all `k ≤ K`
(`A ≥ 0, B ≥ 0`), then `u k ≤ A * exp (B * k)` for all `k ≤ K`. -/
lemma discrete_gronwall {u : ℕ → ℝ} {A B : ℝ} {K : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrec : ∀ k ≤ K, u k ≤ A + B * ∑ j ∈ Finset.range k, u j) :
    ∀ k ≤ K, u k ≤ A * Real.exp (B * (k : ℝ)) := by
  have hpow : ∀ k ≤ K, u k ≤ A * (1 + B) ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hsum : ∑ j ∈ Finset.range k, u j ≤ ∑ j ∈ Finset.range k, A * (1 + B) ^ j :=
        Finset.sum_le_sum fun j hj =>
          ih j (Finset.mem_range.mp hj) (by have := Finset.mem_range.mp hj; omega)
      have hgeom : A + B * ∑ j ∈ Finset.range k, A * (1 + B) ^ j = A * (1 + B) ^ k := by
        clear hsum ih hrec hk
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, mul_add, ← add_assoc, ihk]
          ring
      calc u k ≤ A + B * ∑ j ∈ Finset.range k, u j := hrec k hk
        _ ≤ A + B * ∑ j ∈ Finset.range k, A * (1 + B) ^ j :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hB)
        _ = A * (1 + B) ^ k := hgeom
  intro k hk
  calc u k ≤ A * (1 + B) ^ k := hpow k hk
    _ ≤ A * (Real.exp B) ^ k := by
        refine mul_le_mul_of_nonneg_left ?_ hA
        exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp B]) k
    _ = A * Real.exp (B * (k : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 2; ring

end TheoryLab.Support.FiniteDoob
