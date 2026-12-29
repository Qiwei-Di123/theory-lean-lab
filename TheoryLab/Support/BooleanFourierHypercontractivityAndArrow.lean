import Mathlib

/-!
# A51 (`A-16` | NEW Level-2 Frontier: Boolean Walsh–Fourier Analysis, Bonami–Beckner Hypercontractivity, Noise Stability & Kalai's Fourier Proof of Arrow's Impossibility Theorem)

Opens brand-new Level-2 frontier **`A-16`** (**232nd Lean file**), establishing the foundational
harmonic analysis of the Boolean hypercube `{±1}^n` — a cornerstone of learning theory, circuit
sensitivity, neural-network parity hardness, and social choice theory:

1. **Walsh–Fourier Basis, Parseval, Boolean Influence, Poincaré & Degree-1 Classification
   (`boolean_fourier_parseval_and_poincare`)**:
   - Exact `Fin n → Bool` Walsh characters `walsh S x = ∏_{i ∈ S} sgnB (x i)`, multiplication law
     `χ_S χ_T = χ_{S Δ T}`, exact orthonormality, Fourier inversion, Plancherel, Parseval, and
     variance formula `Var(f) = ∑_{S ≠ ∅} f̂(S)²`.
   - Exact discrete coordinate derivative `bDeriv i f`, influence identity
     `Inf_i(f) = 𝔼[(D_i f)²] = ∑_{S ∋ i} f̂(S)²`, Boolean flip-probability equivalence, total
     influence `I[f] = ∑ |S| f̂(S)²`, and the **Boolean Poincaré Inequality** `Var(f) ≤ I[f]`.
   - Exact **Degree-1 Boolean Classification**: every `±1`-valued Boolean function with
     `∀ S, 2 ≤ |S| → f̂(S) = 0` is either constant `±1` or a dictator/anti-dictator `±x_i`!

2. **Noise Operator, Noise Stability, Bonami–Beckner `(2, 4)` Hypercontractivity & Small-Set Expansion
   (`noise_stability_and_bonami_hypercontractivity`)**:
   - Spectral noise operator `T_ρ f = ∑ ρ^{|S|} f̂(S) χ_S`, exact pointwise `ρ`-correlated kernel
     equivalence (`noiseKernel ρ x y`), semigroup law `T_ρ ∘ T_σ = T_{ρσ}`, self-adjointness,
     noise stability `Stab_ρ(f) = ∑ ρ^{|S|} f̂(S)²`, and monotonicity for `0 ≤ ρ ≤ σ`.
   - **Bonami–Beckner `(2, 4)` Hypercontractivity** (ALL `n : ℕ`, ALL `f : (Fin n → Bool) → ℝ`):
     `𝔼[(T_{1/√3} f)⁴] ≤ (𝔼[f²])²`, proved by pure 1-coordinate induction!
   - **Degree-`d` Hypercontractive Moment Bound**: `deg(f) ≤ d ⇒ 𝔼[f⁴] ≤ 9^d (𝔼[f²])²`.
   - **Small-Set Expansion**: for ANY indicator `1_A` with measure `μ = |A| / 2^n`,
     `Stab_{1/3}(1_A) ≤ μ^{3/2}` (proved purely from Bonami + Cauchy–Schwarz!).

3. **Kalai's (2002) Fourier Proof of Full Arrow's Impossibility Theorem
   (`kalai_arrow_impossibility_theorem`)**:
   - Exact `S₃^n` uniform strict-ranking distribution over `Fin 6`, pairwise correlation `𝔼[x_i y_i] = -1/3`,
     and exact Fourier Condorcet-cycle formula
     `Pr[cycle(f, g, h)] = ¼ + ¼ ∑_S (-1/3)^{|S|} (f̂ĝ + ĝĥ + ĥf̂)`.
   - Neutral exact formula `Pr[cycle(f)] = (3/4) ∑_S (1/3 + (-1/3)^{|S|}) f̂(S)²`, quantitative
     **Kalai lower bound** `Pr[cycle(f)] ≥ f̂(∅)² + (2/9) W_{≥2}(f)`, and exact zero-cycle
     characterization `Pr[cycle(f)] = 0 ↔ ∃ i, f = x_i ∨ f = !x_i`.
   - **Full Non-Neutral Arrow's Impossibility Theorem**: for ANY three unanimous Boolean aggregators
     `f, g, h` (NO neutrality or monotonicity assumed!), absence of Condorcet cycles forces
     `f = g = h` odd (6-line `S₃` cyclic argument) and **`∃! i : Fin n, f = g = h = (· i)`**!

4. **Concrete Witnesses (`boolean_fourier_arrow_a51_witness`)**:
   - `Maj_3`: exact Fourier coefficients `(1/2, 1/2, 1/2, -1/2)`, `I[Maj_3] = 3/2 > 1 = Var`,
     `Stab_ρ(Maj_3) = (3ρ + ρ³)/4`, and exact Condorcet paradox probability **`1/18`** hitting
     Kalai's `(2/9) W_{≥2}` bound tightly!
   - `Parity_3`: `I = 3`, `Stab_ρ = ρ³`, and `Pr[cycle] = 2/9` (global minimum on `|S| ≥ 2`).
   - `AND_2` small-set expansion: `μ = 1/4`, `Stab_{1/3}(AND_2) = 1/9 ≤ 1/8 = μ^{3/2}`.
   - Explicit 2-voter `(AND, AND, OR)` unanimous profile producing a Condorcet cycle!
-/

namespace TheoryLab.NNSubRiemannian.A51

open scoped BigOperators

/-! ### Section 1: Boolean Hypercube, Walsh–Fourier Basis, Influence & Poincaré -/

/-- Sign encoding `false ↦ +1`, `true ↦ -1`. -/
def sgnB (b : Bool) : ℝ := if b then -1 else 1

lemma sgnB_sq (b : Bool) : sgnB b ^ 2 = 1 := by cases b <;> norm_num [sgnB]

lemma sgnB_mul_self (b : Bool) : sgnB b * sgnB b = 1 := by cases b <;> norm_num [sgnB]

lemma sgnB_xor (a b : Bool) : sgnB (xor a b) = sgnB a * sgnB b := by
  cases a <;> cases b <;> norm_num [sgnB]

lemma sgnB_not (b : Bool) : sgnB (!b) = -sgnB b := by cases b <;> norm_num [sgnB]

lemma sgnB_inj : Function.Injective sgnB := fun a b h => by
  cases a <;> cases b
  · rfl
  · norm_num [sgnB] at h
  · norm_num [sgnB] at h
  · rfl

/-- Uniform expectation on `{false, true}^n`. -/
noncomputable def bExp {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, f x

/-- Uniform `L²` inner product on `{false, true}^n`. -/
noncomputable def bInner {n : ℕ} (f g : (Fin n → Bool) → ℝ) : ℝ :=
  bExp (fun x => f x * g x)

/-- Variance on `{false, true}^n`. -/
noncomputable def bVar {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  bExp (fun x => (f x - bExp f) ^ 2)

/-- Walsh character `χ_S(x) = ∏_{i ∈ S} sgnB (x i)`. -/
def walsh {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, sgnB (x i)

/-- Fourier coefficient `f̂(S) = ⟨f, χ_S⟩`. -/
noncomputable def bHat {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  bInner f (walsh S)

/-- Coordinate assignment `x` with bit `i` set to `b`. -/
def setCoord {n : ℕ} (i : Fin n) (x : Fin n → Bool) (b : Bool) : Fin n → Bool :=
  Function.update x i b

/-- Discrete coordinate derivative `D_i f(x) = (f(x_{i←0}) - f(x_{i←1})) / 2`. -/
noncomputable def bDeriv {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  (f (setCoord i x false) - f (setCoord i x true)) / 2

/-- Influence of coordinate `i`: `Inf_i(f) = 𝔼[(D_i f)²]`. -/
noncomputable def bInf {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) : ℝ :=
  bExp (fun x => bDeriv i f x ^ 2)

/-- Total influence `I[f] = ∑_i Inf_i(f)`. -/
noncomputable def bTotalInf {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ i : Fin n, bInf i f

lemma bExp_const {n : ℕ} (c : ℝ) : bExp (fun _ : Fin n → Bool => c) = c := by
  simp only [bExp, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact inv_mul_cancel_left₀ (by positivity) c

lemma bExp_add {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    bExp (fun x => f x + g x) = bExp f + bExp g := by
  simp only [bExp, Finset.sum_add_distrib, mul_add]

lemma bExp_smul {n : ℕ} (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    bExp (fun x => c * f x) = c * bExp f := by
  simp only [bExp, ← Finset.mul_sum]; ring

lemma bExp_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → Bool) → ℝ) :
    bExp (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, bExp (f i) := by
  simp only [bExp, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma bExp_nonneg {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ bExp f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hf x)

lemma bExp_mono {n : ℕ} {f g : (Fin n → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    bExp f ≤ bExp g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (by positivity)

/-- Bijection splitting `Fin (n + 1) → Bool` into `(Fin n → Bool) × Bool` via `Fin.snoc`. -/
def snocEquiv (n : ℕ) : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun y := (Fin.init y, y (Fin.last n))
  left_inv p := by
    ext i
    · simp [Fin.init, Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv y := Fin.snoc_init_self y

lemma bExp_succ {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    bExp F = bExp (fun x : Fin n → Bool => (F (Fin.snoc x false) + F (Fin.snoc x true)) / 2) := by
  simp only [bExp]
  rw [← Equiv.sum_comp (snocEquiv n), Fintype.sum_prod_type]
  have hsum : ∑ x : Fin n → Bool, ∑ b : Bool, F (Fin.snoc x b) =
      ∑ x : Fin n → Bool, (F (Fin.snoc x false) + F (Fin.snoc x true)) :=
    Finset.sum_congr rfl fun x _ => by rw [Fintype.sum_bool, add_comm]
  change ((2 : ℝ) ^ (n + 1))⁻¹ * ∑ x : Fin n → Bool, ∑ b : Bool, F (Fin.snoc x b) = _
  rw [hsum, pow_succ, mul_inv, ← Finset.sum_div]
  ring

/-- Projection of `S : Finset (Fin (n + 1))` onto the first `n` coordinates. -/
def initSet {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.castSucc ∈ S

lemma walsh_snoc {n : ℕ} (S : Finset (Fin (n + 1))) (x : Fin n → Bool) (b : Bool) :
    walsh S (Fin.snoc x b) =
      (if Fin.last n ∈ S then sgnB b else 1) * walsh (initSet S) x := by
  simp only [walsh]
  have hprod_init : ∏ i ∈ initSet S, sgnB (x i) =
      ∏ j ∈ S.erase (Fin.last n), sgnB ((Fin.snoc x b : Fin (n + 1) → Bool) j) := by
    refine Finset.prod_bij (fun (i : Fin n) _ => i.castSucc) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [initSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, hi⟩
    · intro i₁ _ i₂ _ h; exact Fin.castSucc_injective n h
    · intro j hj
      rcases Finset.mem_erase.mp hj with ⟨hne, hjS⟩
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hne
      exact ⟨i, by simp [initSet, hjS], rfl⟩
    · intro i _; simp [Fin.snoc_castSucc]
  rw [hprod_init]
  by_cases hlast : Fin.last n ∈ S
  · rw [if_pos hlast, ← Finset.mul_prod_erase S _ hlast, Fin.snoc_last]
  · rw [if_neg hlast, one_mul, Finset.erase_eq_of_notMem hlast]

lemma initSet_eq_empty_iff {n : ℕ} {S : Finset (Fin (n + 1))} (hlast : Fin.last n ∉ S) :
    initSet S = ∅ ↔ S = ∅ := by
  constructor
  · intro h
    ext j
    simp only [Finset.notMem_empty, iff_false]
    intro hj
    have hne : j ≠ Fin.last n := fun heq => hlast (heq ▸ hj)
    obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hne
    have : i ∈ initSet S := by simp [initSet, hj]
    rw [h] at this; exact Finset.notMem_empty i this
  · rintro rfl; simp [initSet]

lemma walsh_empty {n : ℕ} (x : Fin n → Bool) : walsh ∅ x = 1 := by
  simp [walsh]

lemma walsh_mul {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    walsh S x * walsh T x = walsh (symmDiff S T) x := by
  simp only [walsh]
  have hdS : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
  have hdT : Disjoint (T \ S) (S ∩ T) := by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S
  have hLHS : ∏ i ∈ S, sgnB (x i) = (∏ i ∈ S \ T, sgnB (x i)) * ∏ i ∈ S ∩ T, sgnB (x i) := by
    rw [← Finset.prod_union hdS, Finset.sdiff_union_inter]
  have hRHS : ∏ i ∈ T, sgnB (x i) = (∏ i ∈ T \ S, sgnB (x i)) * ∏ i ∈ S ∩ T, sgnB (x i) := by
    rw [← Finset.prod_union hdT, Finset.inter_comm, Finset.sdiff_union_inter]
  have hsd : symmDiff S T = (S \ T) ∪ (T \ S) := by
    ext i; simp [Finset.mem_symmDiff]
  have hdsd : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff
  have hsq : (∏ i ∈ S ∩ T, sgnB (x i)) * (∏ i ∈ S ∩ T, sgnB (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => sgnB_mul_self (x i)
  rw [hLHS, hRHS, hsd, Finset.prod_union hdsd]
  calc ((∏ i ∈ S \ T, sgnB (x i)) * ∏ i ∈ S ∩ T, sgnB (x i)) *
        ((∏ i ∈ T \ S, sgnB (x i)) * ∏ i ∈ S ∩ T, sgnB (x i))
      = ((∏ i ∈ S \ T, sgnB (x i)) * ∏ i ∈ T \ S, sgnB (x i)) *
          ((∏ i ∈ S ∩ T, sgnB (x i)) * ∏ i ∈ S ∩ T, sgnB (x i)) := by ring
    _ = (∏ i ∈ S \ T, sgnB (x i)) * ∏ i ∈ T \ S, sgnB (x i) := by rw [hsq, mul_one]

lemma bExp_walsh {n : ℕ} (S : Finset (Fin n)) :
    bExp (walsh S) = if S = ∅ then 1 else 0 := by
  induction n with
  | zero =>
    have hS : S = ∅ := Subsingleton.elim _ _
    subst hS; rw [if_pos rfl, show walsh (∅ : Finset (Fin 0)) = fun _ => 1 from funext walsh_empty,
      bExp_const]
  | succ n ih =>
    rw [bExp_succ]
    by_cases hlast : Fin.last n ∈ S
    · have hne : S ≠ ∅ := fun h0 => by rw [h0] at hlast; exact Finset.notMem_empty _ hlast
      rw [if_neg hne]
      have hzero : (fun x : Fin n → Bool =>
          (walsh S (Fin.snoc x false) + walsh S (Fin.snoc x true)) / 2) = fun _ => 0 := by
        funext x; simp only [walsh_snoc, if_pos hlast, sgnB, ↓reduceIte, Bool.false_eq_true]; ring
      rw [hzero, bExp_const]
    · have hsimp : (fun x : Fin n → Bool =>
          (walsh S (Fin.snoc x false) + walsh S (Fin.snoc x true)) / 2) = walsh (initSet S) := by
        funext x; simp only [walsh_snoc, if_neg hlast, one_mul]; ring
      rw [hsimp, ih (initSet S)]
      simp only [initSet_eq_empty_iff hlast]

lemma bInner_walsh {n : ℕ} (S T : Finset (Fin n)) :
    bInner (walsh S) (walsh T) = if S = T then 1 else 0 := by
  simp only [bInner, walsh_mul, bExp_walsh]
  by_cases h : S = T
  · subst h; simp
  · simp [h]

lemma sum_walsh_mul {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), walsh S y * walsh S x = if x = y then (2 : ℝ) ^ n else 0 := by
  have hprod : ∑ S : Finset (Fin n), walsh S y * walsh S x =
      ∏ i : Fin n, (1 + sgnB (xor (y i) (x i))) := by
    have hpow : (Finset.univ : Finset (Finset (Fin n))) = Finset.univ.powerset := by
      ext S; simp
    rw [hpow, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [walsh, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (sgnB_xor (y i) (x i)).symm
  rw [hprod]
  by_cases hxy : x = y
  · subst hxy
    simp [sgnB]; norm_num
  · rw [if_neg hxy]
    have hne : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push_neg at hall; exact hxy (funext hall)
    rcases hne with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hx : x i <;> cases hy : y i <;> simp_all [sgnB]

/-- Exact Fourier inversion formula on `{false, true}^n`. -/
lemma fourier_inversion {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ S : Finset (Fin n), bHat f S * walsh S x := by
  simp only [bHat, bInner, bExp, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∑ y : Fin n → Bool, ∑ S : Finset (Fin n), f y * (walsh S y * walsh S x) =
      ∑ y : Fin n → Bool, f y * (if x = y then (2 : ℝ) ^ n else 0) :=
    Finset.sum_congr rfl fun y _ => by
      rw [← Finset.mul_sum, sum_walsh_mul]
  rw [hinner]
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  simp only [↓reduceIte]
  rw [mul_comm (f x), inv_mul_cancel_left₀ (by positivity)]

lemma bInner_fourier_sum {n : ℕ} (c : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    bInner (fun x => ∑ T : Finset (Fin n), c T * walsh T x) (walsh S) = c S := by
  simp only [bInner, Finset.sum_mul]
  rw [bExp_sum]
  have hterm : ∀ T : Finset (Fin n),
      bExp (fun x => c T * walsh T x * walsh S x) = c T * (if T = S then 1 else 0) := fun T => by
    have : (fun x => c T * walsh T x * walsh S x) = fun x => c T * (walsh T x * walsh S x) := by
      funext x; ring
    rw [this, bExp_smul]; exact congrArg (c T * ·) (bInner_walsh T S)
  rw [Finset.sum_congr rfl fun T _ => hterm T]
  rw [Finset.sum_eq_single S (fun T _ hT => by simp [hT]) (by simp)]
  simp

lemma walsh_setCoord_diff {n : ℕ} (i : Fin n) (T : Finset (Fin n)) (x : Fin n → Bool) :
    (walsh T (setCoord i x false) - walsh T (setCoord i x true)) / 2 =
      if i ∈ T then walsh (T.erase i) x else 0 := by
  have heq_erase : ∀ b : Bool,
      ∏ j ∈ T.erase i, sgnB (setCoord i x b j) = walsh (T.erase i) x := fun b =>
    Finset.prod_congr rfl fun j hj => by
      simp [setCoord, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  by_cases hi : i ∈ T
  · rw [if_pos hi, walsh, walsh, ← Finset.mul_prod_erase T _ hi, ← Finset.mul_prod_erase T _ hi,
      heq_erase false, heq_erase true]
    simp only [setCoord, Function.update_self, sgnB]; norm_num
  · rw [if_neg hi]
    have hf : walsh T (setCoord i x false) = walsh T x :=
      Finset.prod_congr rfl fun j hj => by
        simp [setCoord, Function.update_of_ne (fun h : j = i => hi (h ▸ hj))]
    have ht : walsh T (setCoord i x true) = walsh T x :=
      Finset.prod_congr rfl fun j hj => by
        simp [setCoord, Function.update_of_ne (fun h : j = i => hi (h ▸ hj))]
    rw [hf, ht]; ring

lemma bDeriv_eq_fourier {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    bDeriv i f x = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
      bHat f (insert i S) * walsh S x := by
  simp only [bDeriv]
  conv_lhs => rw [fourier_inversion f (setCoord i x false), fourier_inversion f (setCoord i x true)]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  have hterm : ∀ T : Finset (Fin n),
      (bHat f T * walsh T (setCoord i x false) - bHat f T * walsh T (setCoord i x true)) / 2 =
        if i ∈ T then bHat f T * walsh (T.erase i) x else 0 := fun T => by
    have := walsh_setCoord_diff i T x
    by_cases hi : i ∈ T
    · rw [if_pos hi] at this ⊢
      calc (bHat f T * walsh T (setCoord i x false) - bHat f T * walsh T (setCoord i x true)) / 2
          = bHat f T * ((walsh T (setCoord i x false) - walsh T (setCoord i x true)) / 2) := by ring
        _ = bHat f T * walsh (T.erase i) x := by rw [this]
    · rw [if_neg hi] at this ⊢
      calc (bHat f T * walsh T (setCoord i x false) - bHat f T * walsh T (setCoord i x true)) / 2
          = bHat f T * ((walsh T (setCoord i x false) - walsh T (setCoord i x true)) / 2) := by ring
        _ = 0 := by rw [this, mul_zero]
  rw [Finset.sum_congr rfl fun T _ => hterm T, ← Finset.sum_filter]
  refine Finset.sum_bij (fun T _ => T.erase i) ?_ ?_ ?_ ?_
  · intro T _; simp
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 : i ∈ T₁ := (Finset.mem_filter.mp hT₁).2
    have h2 : i ∈ T₂ := (Finset.mem_filter.mp hT₂).2
    rw [← Finset.insert_erase h1, ← Finset.insert_erase h2]
    exact congrArg (insert i) heq
  · intro S hS
    have hnot : i ∉ S := (Finset.mem_filter.mp hS).2
    exact ⟨insert i S, by simp, Finset.erase_insert hnot⟩
  · intro T hT
    have h1 : i ∈ T := (Finset.mem_filter.mp hT).2
    rw [Finset.insert_erase h1]

lemma bHat_bDeriv {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    bHat (bDeriv i f) S = if i ∈ S then 0 else bHat f (insert i S) := by
  have heq : bDeriv i f = fun x => ∑ T : Finset (Fin n),
      (if i ∈ T then 0 else bHat f (insert i T)) * walsh T x := by
    funext x
    rw [bDeriv_eq_fourier, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hi : i ∈ T <;> simp [hi]
  rw [bHat, heq, bInner_fourier_sum]

private lemma symmDiff_singleton_pair {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    symmDiff ({a} : Finset α) {b} = {a, b} := by
  ext m
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, hab⟩
    · exact Or.inr ⟨rfl, hab.symm⟩

private lemma bool_deg1_classify_aux {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hpars_f : bExp (fun x => sgnB (f x) ^ 2) = ∑ S : Finset (Fin n), bHat (fun x => sgnB (f x)) S ^ 2)
    (hdeg : ∀ S : Finset (Fin n), 2 ≤ S.card → bHat (fun x => sgnB (f x)) S = 0) :
    (∀ x, f x = false) ∨ (∀ x, f x = true) ∨
      ∃ i : Fin n, (∀ x, f x = x i) ∨ (∀ x, f x = !x i) := by
  let fR : (Fin n → Bool) → ℝ := fun x => sgnB (f x)
  let c : ℝ := bHat fR ∅
  let a : Fin n → ℝ := fun i => bHat fR {i}
  have hfR_eq : ∀ x, fR x = c + ∑ i : Fin n, a i * sgnB (x i) := fun x => by
    rw [fourier_inversion fR x]
    rw [← Finset.add_sum_erase Finset.univ (fun S => bHat fR S * walsh S x) (Finset.mem_univ ∅)]
    simp only [walsh_empty, mul_one]
    congr 1
    have hsub : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), bHat fR S * walsh S x =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1), bHat fR S * walsh S x := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase ∅) (fun S => S.card = 1)]
      have hz : ∑ S ∈ (Finset.univ.erase ∅).filter (fun S : Finset (Fin n) => ¬S.card = 1),
          bHat fR S * walsh S x = 0 :=
        Finset.sum_eq_zero fun S hS => by
          rcases Finset.mem_filter.mp hS with ⟨hne, hnc⟩
          have hc0 : S.card ≠ 0 := by
            intro h0; exact (Finset.ne_of_mem_erase hne) (Finset.card_eq_zero.mp h0)
          rw [hdeg S (by omega), zero_mul]
      rw [hz, add_zero]
      congr 1; ext S; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
        and_true]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨fun h0 => by simp [h0] at h, h⟩
    rw [hsub]
    refine Finset.sum_bij (fun S hS => (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2).choose_spec
      have h2 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₂).2).choose_spec
      rw [h1, h2]
      exact congrArg (fun u : Fin n => ({u} : Finset (Fin n))) heq
    · intro i _; exact ⟨{i}, by simp, by
        have h := (Finset.card_eq_one.mp (by simp : ({i} : Finset (Fin n)).card = 1)).choose_spec
        exact (Finset.singleton_injective h).symm⟩
    · intro S hS
      have h := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose_spec
      simp only [a, walsh]
      conv_lhs => rw [h]
      simp
  have hsq1 : ∀ x, fR x ^ 2 = 1 := fun x => sgnB_sq (f x)
  have hpars1 : c ^ 2 + ∑ i : Fin n, a i ^ 2 = 1 := by
    have h1 : bExp (fun x => fR x ^ 2) = 1 := by simp only [hsq1, bExp_const]
    rw [hpars_f] at h1
    rw [← Finset.add_sum_erase Finset.univ (fun S => bHat fR S ^ 2) (Finset.mem_univ ∅)] at h1
    have hsub : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), bHat fR S ^ 2 =
        ∑ i : Fin n, a i ^ 2 := by
      have hfilt : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), bHat fR S ^ 2 =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1), bHat fR S ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase ∅) (fun S => S.card = 1)]
        have hz : ∑ S ∈ (Finset.univ.erase ∅).filter (fun S : Finset (Fin n) => ¬S.card = 1),
            bHat fR S ^ 2 = 0 :=
          Finset.sum_eq_zero fun S hS => by
            rcases Finset.mem_filter.mp hS with ⟨hne, hnc⟩
            have hc0 : S.card ≠ 0 := by
              intro h0; exact (Finset.ne_of_mem_erase hne) (Finset.card_eq_zero.mp h0)
            rw [hdeg S (by omega)]; norm_num
        rw [hz, add_zero]; congr 1; ext S
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨fun h0 => by simp [h0] at h, h⟩⟩
      rw [hfilt]
      refine Finset.sum_bij (fun S hS => (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [(Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2).choose_spec,
            (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₂).2).choose_spec]
        exact congrArg (fun u : Fin n => ({u} : Finset (Fin n))) heq
      · intro i _; exact ⟨{i}, by simp,
          (Finset.singleton_injective
            (Finset.card_eq_one.mp (by simp : ({i} : Finset (Fin n)).card = 1)).choose_spec).symm⟩
      · intro S hS
        simp only [a]; rw [← (Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2).choose_spec]
    rwa [hsub] at h1
  -- Expand fR² and extract Fourier coefficients at {j} and {j, k}
  have hfR_sq_exp : ∀ x, fR x ^ 2 = c ^ 2 +
      ∑ k : Fin n, (2 * c * a k) * walsh {k} x +
      ∑ k : Fin n, ∑ l : Fin n, (a k * a l) * (walsh {k} x * walsh {l} x) := fun x => by
    rw [hfR_eq x]
    have hmul : (∑ k : Fin n, a k * sgnB (x k)) * (∑ l : Fin n, a l * sgnB (x l)) =
        ∑ k : Fin n, ∑ l : Fin n, (a k * a l) * (walsh {k} x * walsh {l} x) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      simp [walsh]; ring
    have hlin : 2 * c * ∑ k : Fin n, a k * sgnB (x k) =
        ∑ k : Fin n, (2 * c * a k) * walsh {k} x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp [walsh]; ring
    linear_combination hmul + hlin
  have hca_zero : ∀ j : Fin n, c * a j = 0 := fun j => by
    have h0 : bInner (fun x => fR x ^ 2) (walsh {j}) = 0 := by
      simp only [hsq1, bInner, one_mul, bExp_walsh]; simp
    have hlhs : bInner (fun x => fR x ^ 2) (walsh {j}) = 2 * c * a j := by
      simp only [bInner, hfR_sq_exp, add_mul, Finset.sum_mul]
      rw [bExp_add, bExp_add, bExp_sum, bExp_sum]
      have h1 : bExp (fun x => c ^ 2 * walsh {j} x) = 0 := by
        rw [bExp_smul, bExp_walsh]; simp
      have h2 : ∑ k : Fin n, bExp (fun x => (2 * c * a k) * walsh {k} x * walsh {j} x) =
          2 * c * a j := by
        have ht : ∀ k : Fin n, bExp (fun x => (2 * c * a k) * walsh {k} x * walsh {j} x) =
            (2 * c * a k) * (if ({k} : Finset (Fin n)) = {j} then 1 else 0) := fun k => by
          rw [show (fun x => (2 * c * a k) * walsh {k} x * walsh {j} x) =
              fun x => (2 * c * a k) * (walsh {k} x * walsh {j} x) from funext fun _ => by ring,
            bExp_smul]
          exact congrArg _ (bInner_walsh {k} {j})
        rw [Finset.sum_congr rfl fun k _ => ht k, Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · simp
      have h3 : ∑ k : Fin n, bExp (fun x => ∑ l : Fin n,
          (a k * a l) * (walsh {k} x * walsh {l} x) * walsh {j} x) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [bExp_sum]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [show (fun x => (a k * a l) * (walsh {k} x * walsh {l} x) * walsh {j} x) =
            fun x => (a k * a l) * (walsh (symmDiff {k} {l}) x * walsh {j} x) from
            funext fun _ => by rw [walsh_mul]; ring, bExp_smul]
        have hne : symmDiff ({k} : Finset (Fin n)) {l} ≠ {j} := fun h => by
          have hc := congrArg Finset.card h
          by_cases hkl : k = l
          · subst hkl; simp at hc
          · have hpair : symmDiff ({k} : Finset (Fin n)) {l} = {k, l} := symmDiff_singleton_pair hkl
            rw [hpair, Finset.card_pair hkl] at hc; simp at hc
        rw [show bExp (fun x => walsh (symmDiff {k} {l}) x * walsh {j} x) =
            bInner (walsh (symmDiff {k} {l})) (walsh {j}) from rfl, bInner_walsh, if_neg hne,
          mul_zero]
      rw [h1, h2, h3]; ring
    linarith
  have haa_zero : ∀ j k : Fin n, j ≠ k → a j * a k = 0 := fun j k hjk => by
    have hpair : symmDiff ({j} : Finset (Fin n)) {k} = {j, k} := symmDiff_singleton_pair hjk
    have h0 : bInner (fun x => fR x ^ 2) (walsh {j, k}) = 0 := by
      have hne : ({j, k} : Finset (Fin n)) ≠ ∅ := by simp
      simp only [hsq1, bInner, one_mul, bExp_walsh, if_neg hne]
    have hcard_jk : ({j, k} : Finset (Fin n)).card = 2 := Finset.card_pair hjk
    have hlhs : bInner (fun x => fR x ^ 2) (walsh {j, k}) = 2 * a j * a k := by
      simp only [bInner, hfR_sq_exp, add_mul, Finset.sum_mul]
      rw [bExp_add, bExp_add, bExp_sum, bExp_sum]
      have h1 : bExp (fun x => c ^ 2 * walsh {j, k} x) = 0 := by
        rw [bExp_smul, bExp_walsh, if_neg (by simp)]; ring
      have h2 : ∑ m : Fin n, bExp (fun x => (2 * c * a m) * walsh {m} x * walsh {j, k} x) = 0 :=
        Finset.sum_eq_zero fun m _ => by
          rw [show (fun x => (2 * c * a m) * walsh {m} x * walsh {j, k} x) =
              fun x => (2 * c * a m) * (walsh {m} x * walsh {j, k} x) from funext fun _ => by ring,
            bExp_smul]
          have hne : ({m} : Finset (Fin n)) ≠ {j, k} := fun h => by
            have := congrArg Finset.card h; simp [hcard_jk] at this
          rw [show bExp (fun x => walsh {m} x * walsh {j, k} x) =
              bInner (walsh {m}) (walsh {j, k}) from rfl, bInner_walsh, if_neg hne, mul_zero]
      have h3 : ∑ p : Fin n, bExp (fun x => ∑ q : Fin n,
          (a p * a q) * (walsh {p} x * walsh {q} x) * walsh {j, k} x) = 2 * a j * a k := by
        have ht : ∀ p q : Fin n,
            bExp (fun x => (a p * a q) * (walsh {p} x * walsh {q} x) * walsh {j, k} x) =
              if (p = j ∧ q = k) ∨ (p = k ∧ q = j) then a j * a k else 0 := fun p q => by
          rw [show (fun x => (a p * a q) * (walsh {p} x * walsh {q} x) * walsh {j, k} x) =
              fun x => (a p * a q) * (walsh (symmDiff {p} {q}) x * walsh {j, k} x) from
              funext fun _ => by rw [walsh_mul]; ring, bExp_smul,
            show bExp (fun x => walsh (symmDiff {p} {q}) x * walsh {j, k} x) =
              bInner (walsh (symmDiff {p} {q})) (walsh {j, k}) from rfl, bInner_walsh]
          by_cases heq : (p = j ∧ q = k) ∨ (p = k ∧ q = j)
          · rcases heq with ⟨hpj, hqk⟩ | ⟨hpk, hqj⟩
            · rw [hpj, hqk, hpair, if_pos rfl, if_pos (Or.inl ⟨rfl, rfl⟩)]; ring
            · have hkj : symmDiff ({k} : Finset (Fin n)) {j} = {j, k} := by
                rw [symmDiff_comm, hpair]
              rw [hpk, hqj, hkj, if_pos rfl, if_pos (Or.inr ⟨rfl, rfl⟩)]; ring
          · rw [if_neg heq]
            have hne : symmDiff ({p} : Finset (Fin n)) {q} ≠ {j, k} := fun hs => by
              apply heq
              have hpq : p ≠ q := fun hpq0 => by
                subst hpq0; simp at hs; have := congrArg Finset.card hs; simp [hcard_jk] at this
              have hp_mem : p ∈ symmDiff ({p} : Finset (Fin n)) {q} := by
                simp [Finset.mem_symmDiff, hpq]
              have hq_mem : q ∈ symmDiff ({p} : Finset (Fin n)) {q} := by
                simp [Finset.mem_symmDiff, Ne.symm hpq]
              rw [hs] at hp_mem hq_mem
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem hq_mem
              rcases hp_mem with hpj | hpk <;> rcases hq_mem with hqj | hqk
              · exact absurd (hpj.trans hqj.symm) hpq
              · exact Or.inl ⟨hpj, hqk⟩
              · exact Or.inr ⟨hpk, hqj⟩
              · exact absurd (hpk.trans hqk.symm) hpq
            rw [if_neg hne, mul_zero]
        have hstep : ∀ p : Fin n, bExp (fun x => ∑ q : Fin n,
            (a p * a q) * (walsh {p} x * walsh {q} x) * walsh {j, k} x) =
            if p = j ∨ p = k then a j * a k else 0 := fun p => by
          rw [bExp_sum, Finset.sum_congr rfl fun q _ => ht p q]
          by_cases hpj : p = j
          · subst hpj; rw [if_pos (Or.inl rfl), Finset.sum_eq_single k]
            · simp
            · intro q _ hq; simp [hjk, hq]
            · simp
          · by_cases hpk : p = k
            · subst hpk; rw [if_pos (Or.inr rfl), Finset.sum_eq_single j]
              · simp
              · intro q _ hq; simp [hjk.symm, hq]
              · simp
            · rw [if_neg (by tauto)]
              exact Finset.sum_eq_zero fun q _ => by simp [hpj, hpk]
        rw [Finset.sum_congr rfl fun p _ => hstep p]
        rw [show (∑ p : Fin n, if p = j ∨ p = k then a j * a k else 0) =
            ∑ p ∈ ({j, k} : Finset (Fin n)), a j * a k by
          rw [← Finset.sum_filter]; congr 1; ext p; simp]
        rw [Finset.sum_pair hjk]; ring
      rw [h1, h2, h3]; ring
    linarith
  by_cases hc : c = 0
  · right; right
    rw [hc, zero_pow two_ne_zero, zero_add] at hpars1
    have hex : ∃ i : Fin n, a i ≠ 0 := by
      by_contra hall; push_neg at hall
      simp [hall] at hpars1
    rcases hex with ⟨i, hi⟩
    have hother : ∀ j : Fin n, j ≠ i → a j = 0 := fun j hji =>
      (mul_eq_zero.mp (haa_zero i j hji.symm)).resolve_left hi
    have hsqi : a i ^ 2 = 1 := by
      rw [Finset.sum_eq_single i (fun j _ hji => by rw [hother j hji]; norm_num) (by simp)] at hpars1
      exact hpars1
    have hval : ∀ x, fR x = a i * sgnB (x i) := fun x => by
      rw [hfR_eq x, hc, zero_add, Finset.sum_eq_single i
        (fun j _ hji => by rw [hother j hji, zero_mul]) (by simp)]
    refine ⟨i, ?_⟩
    rcases sq_eq_one_iff.mp hsqi with h1 | hm1
    · left; intro x; apply sgnB_inj; simpa [fR, h1] using hval x
    · right; intro x; apply sgnB_inj; simpa [fR, hm1, sgnB_not] using hval x
  · have hall0 : ∀ j : Fin n, a j = 0 := fun j => (mul_eq_zero.mp (hca_zero j)).resolve_left hc
    have hcsq : c ^ 2 = 1 := by simpa [hall0] using hpars1
    have hval : ∀ x, fR x = c := fun x => by simp [hfR_eq x, hall0]
    rcases sq_eq_one_iff.mp hcsq with h1 | hm1
    · left; intro x; apply sgnB_inj; simpa [fR, h1, sgnB] using hval x
    · right; left; intro x; apply sgnB_inj; simpa [fR, hm1, sgnB] using hval x

/-- **Theorem 1 (`boolean_fourier_parseval_and_poincare`)**:
Plancherel, Parseval, variance formula, exact Boolean influence identity, total influence formula,
Boolean Poincaré inequality `Var(f) ≤ I[f]`, and exact degree-1 Boolean classification. -/
theorem boolean_fourier_parseval_and_poincare :
    -- (1) Plancherel
    (∀ {n : ℕ} (f g : (Fin n → Bool) → ℝ),
      bInner f g = ∑ S : Finset (Fin n), bHat f S * bHat g S) ∧
    -- (2) Parseval
    (∀ {n : ℕ} (f : (Fin n → Bool) → ℝ),
      bExp (fun x => f x ^ 2) = ∑ S : Finset (Fin n), bHat f S ^ 2) ∧
    -- (3) Variance formula
    (∀ {n : ℕ} (f : (Fin n → Bool) → ℝ),
      bVar f = ∑ S ∈ Finset.univ.erase ∅, bHat f S ^ 2) ∧
    -- (4) Influence Fourier formula & Boolean flip probability equivalence
    (∀ {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ),
      bInf i f = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), bHat f S ^ 2) ∧
    (∀ {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → Bool),
      bInf i (fun x => sgnB (f x)) =
        ((2 : ℝ) ^ n)⁻¹ * ((Finset.univ.filter fun x : Fin n → Bool =>
          f (setCoord i x false) ≠ f (setCoord i x true)).card : ℝ)) ∧
    -- (5) Total influence formula & Boolean Poincaré inequality
    (∀ {n : ℕ} (f : (Fin n → Bool) → ℝ),
      bTotalInf f = ∑ S : Finset (Fin n), (S.card : ℝ) * bHat f S ^ 2) ∧
    (∀ {n : ℕ} (f : (Fin n → Bool) → ℝ), bVar f ≤ bTotalInf f) ∧
    -- (6) Exact degree-1 Boolean classification
    (∀ {n : ℕ} (f : (Fin n → Bool) → Bool),
      (∀ S : Finset (Fin n), 2 ≤ S.card → bHat (fun x => sgnB (f x)) S = 0) →
      (∀ x, f x = false) ∨ (∀ x, f x = true) ∨
        ∃ i : Fin n, (∀ x, f x = x i) ∨ (∀ x, f x = !x i)) := by
  have hplanch : ∀ {n : ℕ} (f g : (Fin n → Bool) → ℝ),
      bInner f g = ∑ S : Finset (Fin n), bHat f S * bHat g S := fun {n} f g => by
    simp only [bInner]
    have hfun : (fun x => f x * g x) =
        fun x => ∑ S : Finset (Fin n), bHat g S * (f x * walsh S x) := by
      funext x
      conv_lhs => rw [fourier_inversion g x]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [hfun, bExp_sum]
    exact Finset.sum_congr rfl fun S _ => by
      rw [bExp_smul]; exact mul_comm _ _
  have hpars : ∀ {n : ℕ} (f : (Fin n → Bool) → ℝ),
      bExp (fun x => f x ^ 2) = ∑ S : Finset (Fin n), bHat f S ^ 2 := fun {n} f => by
    have := hplanch f f
    simpa [bInner, sq] using this
  have hvar : ∀ {n : ℕ} (f : (Fin n → Bool) → ℝ),
      bVar f = ∑ S ∈ Finset.univ.erase ∅, bHat f S ^ 2 := fun {n} f => by
    have hmean : bHat f ∅ = bExp f := by simp [bHat, bInner, walsh_empty]
    have hsq : bVar f = bExp (fun x => f x ^ 2) - bExp f ^ 2 := by
      simp only [bVar]
      have : (fun x => (f x - bExp f) ^ 2) =
          fun x => f x ^ 2 + (-2 * bExp f) * f x + bExp f ^ 2 := by funext x; ring
      rw [this, bExp_add, bExp_add, bExp_smul, bExp_const]; ring
    rw [hsq, hpars, ← hmean, ← Finset.add_sum_erase Finset.univ (fun S => bHat f S ^ 2)
      (Finset.mem_univ ∅)]
    ring
  have hinf : ∀ {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ),
      bInf i f = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), bHat f S ^ 2 :=
    fun {n} i f => by
      rw [bInf, hpars]
      simp only [bHat_bDeriv]
      have hterm : ∀ S : Finset (Fin n),
          (if i ∈ S then (0 : ℝ) else bHat f (insert i S)) ^ 2 =
            if i ∉ S then bHat f (insert i S) ^ 2 else 0 := fun S => by
        by_cases hi : i ∈ S <;> simp [hi]
      rw [Finset.sum_congr rfl fun S _ => hterm S, ← Finset.sum_filter]
      refine Finset.sum_bij (fun S _ => insert i S) ?_ ?_ ?_ ?_
      · intro S _; simp
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 : i ∉ S₁ := (Finset.mem_filter.mp hS₁).2
        have h2 : i ∉ S₂ := (Finset.mem_filter.mp hS₂).2
        have := congrArg (fun T : Finset (Fin n) => T.erase i) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      · intro T hT
        have h1 : i ∈ T := (Finset.mem_filter.mp hT).2
        exact ⟨T.erase i, by simp, Finset.insert_erase h1⟩
      · intro _ _; rfl
  have hinf_bool : ∀ {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → Bool),
      bInf i (fun x => sgnB (f x)) =
        ((2 : ℝ) ^ n)⁻¹ * ((Finset.univ.filter fun x : Fin n → Bool =>
          f (setCoord i x false) ≠ f (setCoord i x true)).card : ℝ) := fun {n} i f => by
    simp only [bInf, bExp, bDeriv, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    cases h0 : f (setCoord i x false) <;> cases h1 : f (setCoord i x true) <;> norm_num [sgnB]
  have htot : ∀ {n : ℕ} (f : (Fin n → Bool) → ℝ),
      bTotalInf f = ∑ S : Finset (Fin n), (S.card : ℝ) * bHat f S ^ 2 := fun {n} f => by
    simp only [bTotalInf, hinf, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
  have hpoinc : ∀ {n : ℕ} (f : (Fin n → Bool) → ℝ), bVar f ≤ bTotalInf f := fun {n} f => by
    rw [hvar, htot, ← Finset.add_sum_erase Finset.univ (fun S => (S.card : ℝ) * bHat f S ^ 2)
      (Finset.mem_univ ∅)]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_le_sum fun S hS => ?_
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
    have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hne.card_pos
    exact le_mul_of_one_le_left (sq_nonneg _) h1
  exact ⟨hplanch, hpars, hvar, hinf, hinf_bool, htot, hpoinc,
    fun f hdeg => bool_deg1_classify_aux f (hpars (fun x => sgnB (f x))) hdeg⟩

/-! ### Section 2: Noise Operator, Noise Stability, Bonami–Beckner `(2, 4)` & Small-Set Expansion -/

/-- Spectral noise operator `T_ρ f(x) = ∑_S ρ^{|S|} f̂(S) χ_S(x)`. -/
noncomputable def noiseOp {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ S : Finset (Fin n), ρ ^ S.card * bHat f S * walsh S x

/-- Pointwise `ρ`-correlated transition kernel on `{false, true}^n`. -/
noncomputable def noiseKernel {n : ℕ} (ρ : ℝ) (x y : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, ((1 + ρ * (sgnB (x i) * sgnB (y i))) / 2)

/-- Noise stability `Stab_ρ(f) = ⟨f, T_ρ f⟩`. -/
noncomputable def noiseStab {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  bInner f (noiseOp ρ f)

lemma bHat_noiseOp {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    bHat (noiseOp ρ f) S = ρ ^ S.card * bHat f S :=
  bInner_fourier_sum (fun T => ρ ^ T.card * bHat f T) S

lemma noiseOp_one {n : ℕ} (f : (Fin n → Bool) → ℝ) : noiseOp 1 f = f := by
  funext x; simp only [noiseOp, one_pow, one_mul]; exact (fourier_inversion f x).symm

lemma noiseOp_comp {n : ℕ} (ρ σ : ℝ) (f : (Fin n → Bool) → ℝ) :
    noiseOp ρ (noiseOp σ f) = noiseOp (ρ * σ) f := by
  funext x; simp only [noiseOp, bHat_noiseOp]
  refine Finset.sum_congr rfl fun S _ => by rw [mul_pow]; ring

lemma noiseOp_snoc {n : ℕ} (ρ : ℝ) (F : (Fin (n + 1) → Bool) → ℝ) (x : Fin n → Bool) (b : Bool) :
    let f0 : (Fin n → Bool) → ℝ := fun z => (F (Fin.snoc z false) + F (Fin.snoc z true)) / 2
    let f1 : (Fin n → Bool) → ℝ := fun z => (F (Fin.snoc z false) - F (Fin.snoc z true)) / 2
    noiseOp ρ F (Fin.snoc x b) = noiseOp ρ f0 x + ρ * sgnB b * noiseOp ρ f1 x := by
  intro f0 f1
  have hhat0 : ∀ S : Finset (Fin (n + 1)), Fin.last n ∉ S →
      bHat F S = bHat f0 (initSet S) ∧ S.card = (initSet S).card := fun S hlast => by
    have hb : bHat F S = bHat f0 (initSet S) := by
      simp only [bHat, bInner]; rw [bExp_succ]
      congr 1; funext z
      simp only [walsh_snoc, if_neg hlast, one_mul, f0]; ring
    have hc : S.card = (initSet S).card := by
      symm
      refine Finset.card_bij (fun (i : Fin n) _ => i.castSucc) ?_ ?_ ?_
      · intro i hi
        exact (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h; exact Fin.castSucc_injective n h
      · intro j hj
        have hne : j ≠ Fin.last n := fun h => hlast (h ▸ hj)
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hne
        exact ⟨i, by simp [initSet, hj], rfl⟩
    exact ⟨hb, hc⟩
  have hhat1 : ∀ S : Finset (Fin (n + 1)), Fin.last n ∈ S →
      bHat F S = bHat f1 (initSet S) ∧ S.card = (initSet S).card + 1 := fun S hlast => by
    have hb : bHat F S = bHat f1 (initSet S) := by
      simp only [bHat, bInner]; rw [bExp_succ]
      congr 1; funext z
      simp only [walsh_snoc, if_pos hlast, f1, sgnB, ↓reduceIte, Bool.false_eq_true]; ring
    have hc : S.card = (initSet S).card + 1 := by
      have her : (S.erase (Fin.last n)).card = (initSet S).card := by
        symm
        refine Finset.card_bij (fun (i : Fin n) _ => i.castSucc) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, (Finset.mem_filter.mp hi).2⟩
        · intro i₁ _ i₂ _ h; exact Fin.castSucc_injective n h
        · intro j hj
          rcases Finset.mem_erase.mp hj with ⟨hne, hjS⟩
          obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hne
          exact ⟨i, by simp [initSet, hjS], rfl⟩
      rw [← her, Finset.card_erase_of_mem hlast]
      have : 1 ≤ S.card := Finset.card_pos.mpr ⟨Fin.last n, hlast⟩
      omega
    exact ⟨hb, hc⟩
  have hinit_inj : ∀ S₁ S₂ : Finset (Fin (n + 1)),
      (Fin.last n ∈ S₁ ↔ Fin.last n ∈ S₂) → initSet S₁ = initSet S₂ → S₁ = S₂ := by
    intro S₁ S₂ hiff heq
    ext j
    by_cases hj : j = Fin.last n
    · subst hj; exact hiff
    · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hj
      have := congrArg (fun T : Finset (Fin n) => i ∈ T) heq
      simpa [initSet] using this
  have hmap_surj : ∀ (T : Finset (Fin n)) (flag : Bool),
      ∃ S : Finset (Fin (n + 1)), (Fin.last n ∈ S ↔ flag = true) ∧ initSet S = T := fun T flag => by
    let S0 := T.image Fin.castSucc
    refine ⟨if flag then insert (Fin.last n) S0 else S0, ?_, ?_⟩
    · cases flag <;> simp [S0, Fin.castSucc_ne_last]
    · cases flag <;> ext i <;> simp [initSet, S0, Fin.castSucc_ne_last,
        Fin.castSucc_injective n |>.eq_iff]
  simp only [noiseOp]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin (n + 1)) => Fin.last n ∈ S),
    add_comm]
  congr 1
  · refine Finset.sum_bij (fun S _ => initSet S) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro S₁ h₁ S₂ h₂ heq
      exact hinit_inj S₁ S₂ (by simp [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]) heq
    · intro T _
      obtain ⟨S, hs, hi⟩ := hmap_surj T false
      exact ⟨S, by simp [hs], hi⟩
    · intro S hS
      have hnot : Fin.last n ∉ S := (Finset.mem_filter.mp hS).2
      obtain ⟨hb, hc⟩ := hhat0 S hnot
      rw [hb, hc, walsh_snoc, if_neg hnot, one_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun S _ => initSet S) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro S₁ h₁ S₂ h₂ heq
      exact hinit_inj S₁ S₂ (by simp [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]) heq
    · intro T _
      obtain ⟨S, hs, hi⟩ := hmap_surj T true
      exact ⟨S, by simp [hs], hi⟩
    · intro S hS
      have hin : Fin.last n ∈ S := (Finset.mem_filter.mp hS).2
      obtain ⟨hb, hc⟩ := hhat1 S hin
      rw [hb, hc, pow_succ, walsh_snoc, if_pos hin]; ring

/-- **Theorem 2 (`noise_stability_and_bonami_hypercontractivity`)**:
1. Pointwise `ρ`-correlated kernel equivalence & nonnegativity on `[-1, 1]`.
2. Exact noise stability formula & monotonicity for `0 ≤ ρ ≤ σ`.
3. **Bonami–Beckner `(2, 4)` Hypercontractivity** (all `n`, all `f : (Fin n → Bool) → ℝ`):
   `𝔼[(T_{1/√3} f)⁴] ≤ (𝔼[f²])²`.
4. **Degree-`d` Hypercontractive Moment Bound**: `deg(f) ≤ d ⇒ 𝔼[f⁴] ≤ 9^d (𝔼[f²])²`.
5. **Dual `L^{4/3} → L²` Small-Set Expansion**: `Stab_{1/3}(1_A) ≤ μ^{3/2}`! -/
theorem noise_stability_and_bonami_hypercontractivity :
    -- (1) Pointwise kernel representation & stochasticity on [-1, 1]
    (∀ {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool),
      noiseOp ρ f x = ∑ y : Fin n → Bool, noiseKernel ρ x y * f y) ∧
    (∀ {n : ℕ} (ρ : ℝ) (x y : Fin n → Bool),
      -1 ≤ ρ → ρ ≤ 1 → 0 ≤ noiseKernel ρ x y ∧ ∑ z : Fin n → Bool, noiseKernel ρ x z = 1) ∧
    -- (2) Exact noise stability formula & monotonicity
    (∀ {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ),
      noiseStab ρ f = ∑ S : Finset (Fin n), ρ ^ S.card * bHat f S ^ 2) ∧
    (∀ {n : ℕ} (ρ σ : ℝ) (f : (Fin n → Bool) → ℝ),
      0 ≤ ρ → ρ ≤ σ → noiseStab ρ f ≤ noiseStab σ f) ∧
    -- (3) Bonami–Beckner (2, 4) hypercontractivity for ALL n and ALL f
    (∀ {n : ℕ} (f : (Fin n → Bool) → ℝ),
      bExp (fun x => noiseOp ((Real.sqrt 3)⁻¹) f x ^ 4) ≤ (bExp (fun x => f x ^ 2)) ^ 2) ∧
    -- (4) Degree-d polynomial 4th-moment hypercontractivity
    (∀ {n d : ℕ} (f : (Fin n → Bool) → ℝ),
      (∀ S : Finset (Fin n), d < S.card → bHat f S = 0) →
      bExp (fun x => f x ^ 4) ≤ (9 : ℝ) ^ d * (bExp (fun x => f x ^ 2)) ^ 2) ∧
    -- (5) Small-set expansion: Stab_{1/3}(1_A) ≤ √(μ³) = μ^{3/2}
    (∀ {n : ℕ} (A : Finset (Fin n → Bool)),
      let indA : (Fin n → Bool) → ℝ := fun x => if x ∈ A then 1 else 0
      let μ : ℝ := (A.card : ℝ) / (2 : ℝ) ^ n
      noiseStab (1 / 3) indA ≤ Real.sqrt (μ ^ 3)) := by
  have hker : ∀ {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool),
      noiseOp ρ f x = ∑ y : Fin n → Bool, noiseKernel ρ x y * f y := fun {n} ρ f x => by
    have hk_exp : ∀ y : Fin n → Bool,
        noiseKernel ρ x y = ((2 : ℝ) ^ n)⁻¹ *
          ∑ S : Finset (Fin n), ρ ^ S.card * walsh S x * walsh S y := fun y => by
      have h1 : noiseKernel ρ x y = ((2 : ℝ) ^ n)⁻¹ *
          ∏ i : Fin n, (1 + ρ * (sgnB (x i) * sgnB (y i))) := by
        simp only [noiseKernel, div_eq_inv_mul, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, inv_pow]
      rw [h1]; congr 1
      rw [show (Finset.univ : Finset (Finset (Fin n))) = Finset.univ.powerset by ext S; simp,
        Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [walsh, Finset.prod_mul_distrib, Finset.prod_const]; ring
    simp only [hk_exp, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [noiseOp, bHat, bInner, bExp]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by ring
  have hstab : ∀ {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ),
      noiseStab ρ f = ∑ S : Finset (Fin n), ρ ^ S.card * bHat f S ^ 2 := fun {n} ρ f => by
    rw [noiseStab, boolean_fourier_parseval_and_poincare.1]
    exact Finset.sum_congr rfl fun S _ => by rw [bHat_noiseOp]; ring
  have hbonami : ∀ {n : ℕ} (f : (Fin n → Bool) → ℝ),
      bExp (fun x => noiseOp ((Real.sqrt 3)⁻¹) f x ^ 4) ≤ (bExp (fun x => f x ^ 2)) ^ 2 := by
    set ρ : ℝ := (Real.sqrt 3)⁻¹
    have hsq3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne3 : (Real.sqrt 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hρ2 : ρ ^ 2 = 1 / 3 := by simp only [ρ]; field_simp [hne3]; linarith
    have hρ4 : ρ ^ 4 = 1 / 9 := by
      calc ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
        _ = (1 / 3) ^ 2 := by rw [hρ2]
        _ = 1 / 9 := by norm_num
    intro n
    induction n with
    | zero =>
      intro f
      have hconst : ∀ x : Fin 0 → Bool, noiseOp ρ f x = f x := fun x => by
        have h := fourier_inversion f x
        simp only [noiseOp]
        rw [h]; refine Finset.sum_congr rfl fun S _ => ?_
        have hS : S = ∅ := Subsingleton.elim _ _; subst hS
        simp only [Finset.card_empty, pow_zero, one_mul]
      simp only [hconst, bExp, pow_zero, inv_one, one_mul]
      have hx : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim x Fin.elim0
      rw [hx, Finset.sum_singleton, Finset.sum_singleton]; apply le_of_eq; ring
    | succ n ih =>
      intro F
      let f0 : (Fin n → Bool) → ℝ := fun z => (F (Fin.snoc z false) + F (Fin.snoc z true)) / 2
      let f1 : (Fin n → Bool) → ℝ := fun z => (F (Fin.snoc z false) - F (Fin.snoc z true)) / 2
      let g : (Fin n → Bool) → ℝ := noiseOp ρ f0
      let h : (Fin n → Bool) → ℝ := noiseOp ρ f1
      have hF_sq : bExp (fun y => F y ^ 2) = bExp (fun x => f0 x ^ 2) + bExp (fun x => f1 x ^ 2) := by
        rw [bExp_succ, ← bExp_add]; congr 1; funext x; simp only [f0, f1]; ring
      have hT_eq : bExp (fun y => noiseOp ρ F y ^ 4) =
          bExp (fun x => g x ^ 4 + 2 * (g x ^ 2 * h x ^ 2) + (1 / 9 : ℝ) * h x ^ 4) := by
        rw [bExp_succ]; congr 1; funext x
        rw [noiseOp_snoc ρ F x false, noiseOp_snoc ρ F x true]
        simp only [g, h, f0, f1, sgnB, ↓reduceIte, Bool.false_eq_true]
        linear_combination 6 * g x ^ 2 * h x ^ 2 * hρ2 + h x ^ 4 * hρ4
      have hle_sum : bExp (fun x => g x ^ 4 + 2 * (g x ^ 2 * h x ^ 2) + (1 / 9 : ℝ) * h x ^ 4) ≤
          bExp (fun x => g x ^ 4) + 2 * bExp (fun x => g x ^ 2 * h x ^ 2) +
            bExp (fun x => h x ^ 4) := by
        calc bExp (fun x => g x ^ 4 + 2 * (g x ^ 2 * h x ^ 2) + (1 / 9 : ℝ) * h x ^ 4)
            ≤ bExp (fun x => g x ^ 4 + 2 * (g x ^ 2 * h x ^ 2) + h x ^ 4) :=
              bExp_mono fun x => by nlinarith [pow_nonneg (sq_nonneg (h x)) 2]
          _ = bExp (fun x => g x ^ 4) + 2 * bExp (fun x => g x ^ 2 * h x ^ 2) +
                bExp (fun x => h x ^ 4) := by rw [bExp_add, bExp_add, bExp_smul]
      have hcs : bExp (fun x => g x ^ 2 * h x ^ 2) ≤
          bExp (fun x => f0 x ^ 2) * bExp (fun x => f1 x ^ 2) := by
        have hcs_sum := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun x : Fin n → Bool => g x ^ 2) (fun x : Fin n → Bool => h x ^ 2)
        have hcs_exp : bExp (fun x => g x ^ 2 * h x ^ 2) ^ 2 ≤
            bExp (fun x => g x ^ 4) * bExp (fun x => h x ^ 4) := by
          simp only [bExp]
          have h1 : (((2 : ℝ) ^ n)⁻¹ * ∑ x, g x ^ 2 * h x ^ 2) ^ 2 =
              (((2 : ℝ) ^ n)⁻¹) ^ 2 * (∑ x, g x ^ 2 * h x ^ 2) ^ 2 := by ring
          have h2 : (((2 : ℝ) ^ n)⁻¹ * ∑ x, g x ^ 4) * (((2 : ℝ) ^ n)⁻¹ * ∑ x, h x ^ 4) =
              (((2 : ℝ) ^ n)⁻¹) ^ 2 * ((∑ x, (g x ^ 2) ^ 2) * (∑ x, (h x ^ 2) ^ 2)) := by
            simp only [show ∀ u : ℝ, (u ^ 2) ^ 2 = u ^ 4 from fun u => by ring]; ring
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_left hcs_sum (sq_nonneg _)
        have hih0 := ih f0
        have hih1 := ih f1
        have hprod_le : bExp (fun x => g x ^ 2 * h x ^ 2) ^ 2 ≤
            (bExp (fun x => f0 x ^ 2) * bExp (fun x => f1 x ^ 2)) ^ 2 :=
          hcs_exp.trans <| by
            rw [mul_pow]
            exact mul_le_mul hih0 hih1 (bExp_nonneg fun x => by positivity) (sq_nonneg _)
        exact le_of_sq_le_sq hprod_le
          (mul_nonneg (bExp_nonneg fun x => sq_nonneg _) (bExp_nonneg fun x => sq_nonneg _))
      rw [hT_eq, hF_sq]
      nlinarith [hle_sum, hcs, ih f0, ih f1]
  refine ⟨hker, ?_, hstab, ?_, hbonami, ?_, ?_⟩
  · -- (1b) Stochasticity of noiseKernel on [-1, 1]
    intro n ρ x y hlo hhi
    refine ⟨Finset.prod_nonneg fun i _ => ?_, ?_⟩
    · have hs : sgnB (x i) * sgnB (y i) = 1 ∨ sgnB (x i) * sgnB (y i) = -1 := by
        cases x i <;> cases y i <;> norm_num [sgnB]
      rcases hs with h | h <;> rw [h] <;> linarith
    · have h := hker ρ (fun _ => 1) x
      simp only [mul_one] at h
      rw [← h, noiseOp]
      rw [Finset.sum_eq_single ∅]
      · simp [bHat, bInner, walsh_empty, bExp_const]
      · intro S _ hS; simp [bHat, bInner, bExp_walsh, hS]
      · simp
  · -- (2b) Monotonicity of noiseStab for 0 ≤ ρ ≤ σ
    intro n ρ σ f hρ hρσ
    rw [hstab, hstab]
    exact Finset.sum_le_sum fun S _ =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hρσ S.card) (sq_nonneg _)
  · -- (4) Degree-d 4th-moment hypercontractivity
    intro n d f hdeg
    let g := noiseOp (Real.sqrt 3) f
    have hinv : noiseOp (Real.sqrt 3)⁻¹ g = f := by
      rw [noiseOp_comp, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', noiseOp_one]
    have hbon := hbonami g
    rw [hinv] at hbon
    have hg_sq : bExp (fun x => g x ^ 2) ≤ (3 : ℝ) ^ d * bExp (fun x => f x ^ 2) := by
      rw [boolean_fourier_parseval_and_poincare.2.1 g, boolean_fourier_parseval_and_poincare.2.1 f,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      rw [bHat_noiseOp, mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul,
        Real.sq_sqrt (by norm_num)]
      by_cases hS : S.card ≤ d
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hS) (sq_nonneg _)
      · rw [hdeg S (by omega)]; simp
    have hsq_le : (bExp (fun x => g x ^ 2)) ^ 2 ≤
        ((3 : ℝ) ^ d * bExp (fun x => f x ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (bExp_nonneg fun x => sq_nonneg _) hg_sq 2
    calc bExp (fun x => f x ^ 4) ≤ (bExp (fun x => g x ^ 2)) ^ 2 := hbon
      _ ≤ ((3 : ℝ) ^ d * bExp (fun x => f x ^ 2)) ^ 2 := hsq_le
      _ = (9 : ℝ) ^ d * (bExp (fun x => f x ^ 2)) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul]; norm_num
  · -- (5) Small-set expansion: Stab_{1/3}(1_A) ≤ √(μ³)
    intro n A indA μ
    set h := noiseOp (1 / 3) indA
    set Sval := noiseStab (1 / 3) indA
    have hSval_nn : 0 ≤ Sval := by
      rw [show Sval = noiseStab (1 / 3) indA from rfl, hstab]
      exact Finset.sum_nonneg fun S _ => mul_nonneg (by positivity) (sq_nonneg _)
    have hμ_nn : 0 ≤ μ := by positivity
    have hS_eq : Sval = bExp (fun x => indA x * h x) := rfl
    have hcs1 : Sval ^ 2 ≤ μ * bExp (fun x => indA x * h x ^ 2) := by
      rw [hS_eq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ indA (fun x => indA x * h x)
      have hind_sq : ∀ x, indA x ^ 2 = indA x := fun x => by
        simp only [indA]; split_ifs <;> norm_num
      have hprod : ∀ x, indA x * (indA x * h x) = indA x * h x := fun x => by
        rw [← mul_assoc, ← sq, hind_sq]
      have hμ_eq : bExp indA = μ := by
        simp [bExp, indA, μ, div_eq_inv_mul]
      simp only [hprod, hind_sq] at hcs
      rw [← hμ_eq]; simp only [bExp]
      calc (((2 : ℝ) ^ n)⁻¹ * ∑ x, indA x * h x) ^ 2
          = (((2 : ℝ) ^ n)⁻¹) ^ 2 * (∑ x, indA x * h x) ^ 2 := by ring
        _ ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 * ((∑ x, indA x) * ∑ x, (indA x * h x) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = ((2 : ℝ) ^ n)⁻¹ * (∑ x, indA x) *
              (((2 : ℝ) ^ n)⁻¹ * ∑ x, indA x * h x ^ 2) := by
            have : ∀ x, (indA x * h x) ^ 2 = indA x * h x ^ 2 := fun x => by
              rw [mul_pow, hind_sq]
            simp only [this]; ring
    have hcs2 : bExp (fun x => indA x * h x ^ 2) ^ 2 ≤ μ * bExp (fun x => h x ^ 4) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ indA (fun x => h x ^ 2)
      have hind_sq : ∀ x, indA x ^ 2 = indA x := fun x => by
        simp only [indA]; split_ifs <;> norm_num
      have hμ_eq : bExp indA = μ := by
        simp [bExp, indA, μ, Finset.card_filter, div_eq_inv_mul]
      simp only [hind_sq] at hcs
      rw [← hμ_eq]; simp only [bExp]
      calc (((2 : ℝ) ^ n)⁻¹ * ∑ x, indA x * h x ^ 2) ^ 2
          = (((2 : ℝ) ^ n)⁻¹) ^ 2 * (∑ x, indA x * h x ^ 2) ^ 2 := by ring
        _ ≤ (((2 : ℝ) ^ n)⁻¹) ^ 2 * ((∑ x, indA x) * ∑ x, (h x ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = ((2 : ℝ) ^ n)⁻¹ * (∑ x, indA x) * (((2 : ℝ) ^ n)⁻¹ * ∑ x, h x ^ 4) := by
            simp only [show ∀ u : ℝ, (u ^ 2) ^ 2 = u ^ 4 from fun u => by ring]; ring
    have hbon_h : bExp (fun x => h x ^ 4) ≤ Sval ^ 2 := by
      let g := noiseOp (Real.sqrt 3)⁻¹ indA
      have hg_eq : noiseOp (Real.sqrt 3)⁻¹ g = h := by
        simp only [g, h, noiseOp_comp]
        congr 1
        have hsq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hne : (Real.sqrt 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hne]; linarith
      have hbon := hbonami g
      rw [hg_eq] at hbon
      have hg_sq : bExp (fun x => g x ^ 2) = Sval := by
        rw [boolean_fourier_parseval_and_poincare.2.1 g, show Sval = noiseStab (1 / 3) indA from rfl,
          hstab]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [show g = noiseOp (Real.sqrt 3)⁻¹ indA from rfl, bHat_noiseOp, mul_pow, ← pow_mul,
          mul_comm S.card 2, pow_mul]
        congr 1; congr 1
        have hsq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hne : (Real.sqrt 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hne]; linarith
      rwa [hg_sq] at hbon
    have hpow4 : Sval ^ 4 ≤ μ ^ 3 * Sval ^ 2 := by
      calc Sval ^ 4 = (Sval ^ 2) ^ 2 := by ring
        _ ≤ (μ * bExp (fun x => indA x * h x ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = μ ^ 2 * bExp (fun x => indA x * h x ^ 2) ^ 2 := by ring
        _ ≤ μ ^ 2 * (μ * bExp (fun x => h x ^ 4)) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = μ ^ 3 * bExp (fun x => h x ^ 4) := by ring
        _ ≤ μ ^ 3 * Sval ^ 2 := mul_le_mul_of_nonneg_left hbon_h (pow_nonneg hμ_nn 3)
    have hsq_le : Sval ^ 2 ≤ μ ^ 3 := by
      by_cases h0 : Sval = 0
      · rw [h0]; norm_num; positivity
      · have hpos : 0 < Sval ^ 2 := sq_pos_of_ne_zero h0
        nlinarith
    exact Real.le_sqrt_of_sq_le hsq_le

/-! ### Section 3: Kalai's (2002) Fourier Proof of Full Arrow's Impossibility Theorem -/

/-- Pairwise vote `A > B` (`false = +1`, `true = -1`) for the 6 strict rankings of `{A, B, C}`.
    Rankings: `0: ABC, 1: ACB, 2: BAC, 3: BCA, 4: CAB, 5: CBA`. -/
def voteX : Fin 6 → Bool := ![false, false, true, true, false, true]
/-- Pairwise vote `B > C` (`false = +1`, `true = -1`). -/
def voteY : Fin 6 → Bool := ![false, true, false, false, true, true]
/-- Pairwise vote `C > A` (`false = +1`, `true = -1`). -/
def voteZ : Fin 6 → Bool := ![true, true, true, false, false, false]

/-- Cyclic rotation of rankings `(x, y, z) ↦ (z, x, y)`. -/
def rotR : Fin 6 → Fin 6 := ![3, 2, 5, 4, 0, 1]

lemma rotR_spec : ∀ r : Fin 6,
    voteX (rotR r) = voteZ r ∧ voteY (rotR r) = voteX r ∧ voteZ (rotR r) = voteY r := by decide

lemma no_indiv_cycle : ∀ r : Fin 6,
    ¬(voteX r = voteY r ∧ voteY r = voteZ r) := by decide

/-- Probability of a Condorcet cycle `(f(x) = g(y) = h(z))` under uniform `S₃^n` rankings. -/
noncomputable def condorcetCycleProb {n : ℕ} (f g h : (Fin n → Bool) → Bool) : ℝ :=
  ((6 : ℝ) ^ n)⁻¹ * ((Finset.univ.filter fun p : Fin n → Fin 6 =>
    f (fun i => voteX (p i)) = g (fun i => voteY (p i)) ∧
    g (fun i => voteY (p i)) = h (fun i => voteZ (p i))).card : ℝ)

lemma s3_pair_fourier {n : ℕ} (v₁ v₂ : Fin 6 → Bool)
    (h1 : ∑ r : Fin 6, sgnB (v₁ r) = 0)
    (h2 : ∑ r : Fin 6, sgnB (v₂ r) = 0)
    (h12 : ∑ r : Fin 6, sgnB (v₁ r) * sgnB (v₂ r) = -2)
    (u w : (Fin n → Bool) → ℝ) :
    ((6 : ℝ) ^ n)⁻¹ * ∑ p : Fin n → Fin 6,
        u (fun i => v₁ (p i)) * w (fun i => v₂ (p i)) =
      ∑ S : Finset (Fin n), (-1 / 3 : ℝ) ^ S.card * bHat u S * bHat w S := by
  have horth : ∀ S T : Finset (Fin n),
      ((6 : ℝ) ^ n)⁻¹ * ∑ p : Fin n → Fin 6,
        walsh S (fun i => v₁ (p i)) * walsh T (fun i => v₂ (p i)) =
      if S = T then (-1 / 3 : ℝ) ^ S.card else 0 := fun S T => by
    have hfactor : ∑ p : Fin n → Fin 6,
          walsh S (fun i => v₁ (p i)) * walsh T (fun i => v₂ (p i)) =
        ∏ i : Fin n, ∑ r : Fin 6,
          (if i ∈ S then sgnB (v₁ r) else 1) * (if i ∈ T then sgnB (v₂ r) else 1) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [walsh, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    rw [hfactor, show ((6 : ℝ) ^ n)⁻¹ = ∏ _i : Fin n, (6 : ℝ)⁻¹ by simp [inv_pow],
      ← Finset.prod_mul_distrib]
    have hcoord : ∀ i : Fin n,
        (6 : ℝ)⁻¹ * ∑ r : Fin 6,
          (if i ∈ S then sgnB (v₁ r) else 1) * (if i ∈ T then sgnB (v₂ r) else 1) =
        if i ∈ S ∧ i ∈ T then (-1 / 3 : ℝ)
        else if i ∉ S ∧ i ∉ T then 1 else 0 := fun i => by
      by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT, h1, h2, h12] <;> norm_num
    rw [Finset.prod_congr rfl fun i _ => hcoord i]
    by_cases hST : S = T
    · subst hST; rw [if_pos rfl]
      have : ∀ i : Fin n,
          (if i ∈ S ∧ i ∈ S then (-1 / 3 : ℝ) else if i ∉ S ∧ i ∉ S then 1 else 0) =
          if i ∈ S then (-1 / 3 : ℝ) else 1 := fun i => by by_cases hi : i ∈ S <;> simp [hi]
      have hfilt_eq : (Finset.univ.filter fun i : Fin n => i ∈ S) = S := by
        ext i; simp
      simp only [this, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
        hfilt_eq, one_pow]
    · rw [if_neg hST]
      have hdiff : ∃ i : Fin n, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
        by_contra hall; push_neg at hall; apply hST; ext i
        constructor
        · intro hi; exact (hall i).1 hi
        · intro hi; by_contra hni; exact (hall i).2 hni hi
      rcases hdiff with ⟨i, ⟨hiS, hiT⟩ | ⟨hiS, hiT⟩⟩
      · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiS, hiT])
      · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiS, hiT])
  have hexp : ∑ p : Fin n → Fin 6, u (fun i => v₁ (p i)) * w (fun i => v₂ (p i)) =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        bHat u S * bHat w T * ∑ p : Fin n → Fin 6,
          walsh S (fun i => v₁ (p i)) * walsh T (fun i => v₂ (p i)) := by
    have hpt : ∀ p : Fin n → Fin 6,
        u (fun i => v₁ (p i)) * w (fun i => v₂ (p i)) =
        ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
          bHat u S * bHat w T * (walsh S (fun i => v₁ (p i)) * walsh T (fun i => v₂ (p i))) :=
      fun p => by
        conv_lhs => rw [fourier_inversion u, fourier_inversion w]
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by ring
    rw [Finset.sum_congr rfl fun p _ => hpt p, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => by rw [← Finset.mul_sum]
  rw [hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.mul_sum]
  have ht : ∀ T : Finset (Fin n),
      ((6 : ℝ) ^ n)⁻¹ * (bHat u S * bHat w T * ∑ p : Fin n → Fin 6,
          walsh S (fun i => v₁ (p i)) * walsh T (fun i => v₂ (p i))) =
        bHat u S * bHat w T * (if S = T then (-1 / 3 : ℝ) ^ S.card else 0) := fun T => by
    let K : ℝ := ∑ p : Fin n → Fin 6, walsh S (fun i => v₁ (p i)) * walsh T (fun i => v₂ (p i))
    have hK : ((6 : ℝ) ^ n)⁻¹ * K = if S = T then (-1 / 3 : ℝ) ^ S.card else 0 := horth S T
    calc ((6 : ℝ) ^ n)⁻¹ * (bHat u S * bHat w T * K)
        = bHat u S * bHat w T * (((6 : ℝ) ^ n)⁻¹ * K) := by ring
      _ = bHat u S * bHat w T * (if S = T then (-1 / 3 : ℝ) ^ S.card else 0) := by rw [hK]
  rw [Finset.sum_congr rfl fun T _ => ht T, Finset.sum_eq_single S
    (fun T _ hT => by simp [Ne.symm hT]) (by simp)]
  simp; ring

/-- **Theorem 3 (`kalai_arrow_impossibility_theorem`)**:
1. Exact pairwise `S₃^n` correlation `-1/3` and exact Fourier formula for `condorcetCycleProb`.
2. Neutral exact formula `Pr[cycle(f)] = (3/4) ∑_S (1/3 + (-1/3)^{|S|}) f̂(S)²` and quantitative
   **Kalai lower bound** `Pr[cycle(f)] ≥ f̂(∅)² + (2/9) W_{≥2}(f)`.
3. Neutral characterization: `Pr[cycle(f)] = 0 ↔ ∃ i, (∀ x, f x = x i) ∨ (∀ x, f x = !x i)`.
4. **Full Non-Neutral Arrow's Impossibility Theorem**: unanimity + IIA + no-3-cycle forces
   `∃! i : Fin n, (∀ x, f x = x i) ∧ (∀ y, g y = y i) ∧ (∀ z, h z = z i)`! -/
theorem kalai_arrow_impossibility_theorem :
    -- (1) General exact Fourier formula for Condorcet cycle probability
    (∀ {n : ℕ} (f g h : (Fin n → Bool) → Bool),
      let fR : (Fin n → Bool) → ℝ := fun x => sgnB (f x)
      let gR : (Fin n → Bool) → ℝ := fun x => sgnB (g x)
      let hR : (Fin n → Bool) → ℝ := fun x => sgnB (h x)
      condorcetCycleProb f g h =
        (1 / 4 : ℝ) + (1 / 4 : ℝ) * ∑ S : Finset (Fin n),
          (-1 / 3 : ℝ) ^ S.card *
            (bHat fR S * bHat gR S + bHat gR S * bHat hR S + bHat hR S * bHat fR S)) ∧
    -- (2) Neutral exact formula & quantitative Kalai lower bound
    (∀ {n : ℕ} (f : (Fin n → Bool) → Bool),
      let fR : (Fin n → Bool) → ℝ := fun x => sgnB (f x)
      condorcetCycleProb f f f =
        (3 / 4 : ℝ) * ∑ S : Finset (Fin n),
          ((1 / 3 : ℝ) + (-1 / 3 : ℝ) ^ S.card) * bHat fR S ^ 2 ∧
      condorcetCycleProb f f f ≥
        bHat fR ∅ ^ 2 + (2 / 9 : ℝ) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card), bHat fR S ^ 2) ∧
    -- (3) Neutral characterization: zero cycles iff dictator or anti-dictator
    (∀ {n : ℕ} (f : (Fin n → Bool) → Bool),
      condorcetCycleProb f f f = 0 ↔
        ∃ i : Fin n, (∀ x, f x = x i) ∨ (∀ x, f x = !x i)) ∧
    -- (4) Full non-neutral Arrow's Impossibility Theorem (unanimity + IIA + no-3-cycle ⇒ ∃! dictator)
    (∀ {n : ℕ} (f g h : (Fin n → Bool) → Bool),
      f (fun _ => false) = false → f (fun _ => true) = true →
      g (fun _ => false) = false → g (fun _ => true) = true →
      h (fun _ => false) = false → h (fun _ => true) = true →
      (∀ p : Fin n → Fin 6,
        ¬(f (fun i => voteX (p i)) = g (fun i => voteY (p i)) ∧
          g (fun i => voteY (p i)) = h (fun i => voteZ (p i)))) →
      ∃! i : Fin n, (∀ x, f x = x i) ∧ (∀ y, g y = y i) ∧ (∀ z, h z = z i)) := by
  have hsx : ∑ r : Fin 6, sgnB (voteX r) = 0 := by simp [Fin.sum_univ_six, voteX, sgnB]
  have hsy : ∑ r : Fin 6, sgnB (voteY r) = 0 := by simp [Fin.sum_univ_six, voteY, sgnB]
  have hsz : ∑ r : Fin 6, sgnB (voteZ r) = 0 := by simp [Fin.sum_univ_six, voteZ, sgnB]
  have hsxy : ∑ r : Fin 6, sgnB (voteX r) * sgnB (voteY r) = -2 := by
    simp [Fin.sum_univ_six, voteX, voteY, sgnB]; norm_num
  have hsyz : ∑ r : Fin 6, sgnB (voteY r) * sgnB (voteZ r) = -2 := by
    simp [Fin.sum_univ_six, voteY, voteZ, sgnB]; norm_num
  have hszx : ∑ r : Fin 6, sgnB (voteZ r) * sgnB (voteX r) = -2 := by
    simp [Fin.sum_univ_six, voteZ, voteX, sgnB]; norm_num
  have hgen : ∀ {n : ℕ} (f g h : (Fin n → Bool) → Bool),
      condorcetCycleProb f g h =
        (1 / 4 : ℝ) + (1 / 4 : ℝ) * ∑ S : Finset (Fin n),
          (-1 / 3 : ℝ) ^ S.card *
            (bHat (fun x => sgnB (f x)) S * bHat (fun x => sgnB (g x)) S +
             bHat (fun x => sgnB (g x)) S * bHat (fun x => sgnB (h x)) S +
             bHat (fun x => sgnB (h x)) S * bHat (fun x => sgnB (f x)) S) :=
    fun {n} f g h => by
      let fR : (Fin n → Bool) → ℝ := fun x => sgnB (f x)
      let gR : (Fin n → Bool) → ℝ := fun x => sgnB (g x)
      let hR : (Fin n → Bool) → ℝ := fun x => sgnB (h x)
      have hind : ∀ a b c : Bool,
          (if a = b ∧ b = c then (1 : ℝ) else 0) =
            (1 + sgnB a * sgnB b + sgnB b * sgnB c + sgnB c * sgnB a) / 4 := fun a b c => by
        cases a <;> cases b <;> cases c <;> norm_num [sgnB]
      have hsum_ind : condorcetCycleProb f g h =
          (1 / 4 : ℝ) * (((6 : ℝ) ^ n)⁻¹ * ∑ _p : Fin n → Fin 6, (1 : ℝ) +
            ((6 : ℝ) ^ n)⁻¹ * ∑ p : Fin n → Fin 6,
              fR (fun i => voteX (p i)) * gR (fun i => voteY (p i)) +
            ((6 : ℝ) ^ n)⁻¹ * ∑ p : Fin n → Fin 6,
              gR (fun i => voteY (p i)) * hR (fun i => voteZ (p i)) +
            ((6 : ℝ) ^ n)⁻¹ * ∑ p : Fin n → Fin 6,
              hR (fun i => voteZ (p i)) * fR (fun i => voteX (p i))) := by
        simp only [condorcetCycleProb, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
          Nat.cast_one, Nat.cast_zero, hind, div_eq_inv_mul, ← Finset.mul_sum,
          Finset.sum_add_distrib, fR, gR, hR]
        ring
      have h1 : ((6 : ℝ) ^ n)⁻¹ * ∑ _p : Fin n → Fin 6, (1 : ℝ) = 1 := by
        simp [Fintype.card_fin]
      rw [hsum_ind, h1, s3_pair_fourier voteX voteY hsx hsy hsxy fR gR,
        s3_pair_fourier voteY voteZ hsy hsz hsyz gR hR,
        s3_pair_fourier voteZ voteX hsz hsx hszx hR fR]
      rw [add_assoc 1, add_assoc 1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        mul_add, mul_one]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun S _ => by simp only [fR, gR, hR]; ring
  have hwt_lb : ∀ k : ℕ, 2 ≤ k → (2 / 9 : ℝ) ≤ (3 / 4 : ℝ) * ((1 / 3 : ℝ) + (-1 / 3 : ℝ) ^ k) :=
    fun k hk => by
      have habs : |(-1 / 3 : ℝ) ^ k| ≤ 1 / 27 ∨ k = 2 := by
        by_cases hk2 : k = 2
        · exact Or.inr hk2
        · left
          rw [abs_pow, show |(-1 / 3 : ℝ)| = 1 / 3 by norm_num]
          calc (1 / 3 : ℝ) ^ k ≤ (1 / 3 : ℝ) ^ 3 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = 1 / 27 := by norm_num
      rcases habs with h3 | rfl
      · have hge := (abs_le.mp h3).1; linarith
      · norm_num
  have hneut_eq : ∀ {n : ℕ} (f : (Fin n → Bool) → Bool),
      condorcetCycleProb f f f =
        (3 / 4 : ℝ) * ∑ S : Finset (Fin n),
          ((1 / 3 : ℝ) + (-1 / 3 : ℝ) ^ S.card) * bHat (fun x => sgnB (f x)) S ^ 2 :=
    fun {n} f => by
      let fR : (Fin n → Bool) → ℝ := fun x => sgnB (f x)
      have hpars1 : ∑ S : Finset (Fin n), bHat fR S ^ 2 = 1 := by
        rw [← boolean_fourier_parseval_and_poincare.2.1 fR]
        simp only [fR, sgnB_sq, bExp_const]
      rw [hgen f f f]
      have hrhs : (1 / 4 : ℝ) = (1 / 4 : ℝ) * ∑ S : Finset (Fin n), bHat fR S ^ 2 := by
        rw [hpars1, mul_one]
      conv_lhs => arg 1; rw [hrhs]
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by simp only [fR]; ring
  have hneut_lb : ∀ {n : ℕ} (f : (Fin n → Bool) → Bool),
      condorcetCycleProb f f f ≥
        bHat (fun x => sgnB (f x)) ∅ ^ 2 + (2 / 9 : ℝ) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
            bHat (fun x => sgnB (f x)) S ^ 2 :=
    fun {n} f => by
      let fR : (Fin n → Bool) → ℝ := fun x => sgnB (f x)
      change condorcetCycleProb f f f ≥ bHat fR ∅ ^ 2 + (2 / 9 : ℝ) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card), bHat fR S ^ 2
      rw [hneut_eq f, Finset.mul_sum, Finset.mul_sum]
      have hsplit : ∑ S : Finset (Fin n),
            (3 / 4 : ℝ) * (((1 / 3 : ℝ) + (-1 / 3 : ℝ) ^ S.card) * bHat fR S ^ 2) =
          bHat fR ∅ ^ 2 +
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
            (3 / 4 : ℝ) * (((1 / 3 : ℝ) + (-1 / 3 : ℝ) ^ S.card) * bHat fR S ^ 2) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
        have h0 : (3 / 4 : ℝ) * (((1 / 3 : ℝ) + (-1 / 3 : ℝ) ^ (∅ : Finset (Fin n)).card) *
            bHat fR ∅ ^ 2) = bHat fR ∅ ^ 2 := by
          simp only [Finset.card_empty, pow_zero]; ring
        rw [h0]; congr 1
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase ∅)
          (fun S : Finset (Fin n) => 2 ≤ S.card)]
        have hz : ∑ S ∈ (Finset.univ.erase ∅).filter (fun S : Finset (Fin n) => ¬2 ≤ S.card),
            (3 / 4 : ℝ) * (((1 / 3 : ℝ) + (-1 / 3 : ℝ) ^ S.card) * bHat fR S ^ 2) = 0 :=
          Finset.sum_eq_zero fun S hS => by
            rcases Finset.mem_filter.mp hS with ⟨hne, hn2⟩
            have hc0 : S.card ≠ 0 := fun h0' =>
              (Finset.ne_of_mem_erase hne) (Finset.card_eq_zero.mp h0')
            have hc1 : S.card = 1 := by omega
            rw [hc1]; norm_num
        rw [hz, add_zero]; congr 1; ext S
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨fun h0' => by simp [h0'] at h, h⟩⟩
      rw [hsplit]
      exact add_le_add le_rfl (Finset.sum_le_sum fun (S : Finset (Fin n)) hS => by
        have := hwt_lb S.card (Finset.mem_filter.mp hS).2
        nlinarith [sq_nonneg (bHat fR S)])
  have hneut_iff : ∀ {n : ℕ} (f : (Fin n → Bool) → Bool),
      condorcetCycleProb f f f = 0 ↔
        ∃ i : Fin n, (∀ x, f x = x i) ∨ (∀ x, f x = !x i) := fun {n} f => by
    let fR : (Fin n → Bool) → ℝ := fun x => sgnB (f x)
    constructor
    · intro hz
      have hlb := hneut_lb f
      rw [hz] at hlb
      have hsum_nn : 0 ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
          bHat fR S ^ 2 := Finset.sum_nonneg fun S _ => sq_nonneg _
      have hc0 : bHat fR ∅ = 0 := by nlinarith [sq_nonneg (bHat fR ∅)]
      have hW0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card),
          bHat fR S ^ 2 = 0 := by nlinarith [sq_nonneg (bHat fR ∅)]
      have hdeg : ∀ S : Finset (Fin n), 2 ≤ S.card → bHat fR S = 0 := fun S hS => by
        have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun T _ => sq_nonneg (bHat fR T)).mp hW0
          S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)
        exact sq_eq_zero_iff.mp hsq0
      rcases boolean_fourier_parseval_and_poincare.2.2.2.2.2.2.2 f hdeg with hf | ht | hdict
      · exfalso
        have : bHat fR ∅ = 1 := by simp [fR, hf, bHat, bInner, walsh_empty, sgnB, bExp_const]
        linarith
      · exfalso
        have : bHat fR ∅ = -1 := by simp [fR, ht, bHat, bInner, walsh_empty, sgnB, bExp_const]
        linarith
      · exact hdict
    · rintro ⟨i, hi | hi⟩
      · have hempty : (Finset.univ.filter fun p : Fin n → Fin 6 =>
            f (fun j => voteX (p j)) = f (fun j => voteY (p j)) ∧
            f (fun j => voteY (p j)) = f (fun j => voteZ (p j))) = ∅ := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, hi]; exact no_indiv_cycle (p i)
        simp [condorcetCycleProb, hempty]
      · have hempty : (Finset.univ.filter fun p : Fin n → Fin 6 =>
            f (fun j => voteX (p j)) = f (fun j => voteY (p j)) ∧
            f (fun j => voteY (p j)) = f (fun j => voteZ (p j))) = ∅ := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, hi, Bool.not_inj_iff]; exact no_indiv_cycle (p i)
        simp [condorcetCycleProb, hempty]
  refine ⟨hgen, fun f => ⟨hneut_eq f, hneut_lb f⟩, hneut_iff, ?_⟩
  -- (4) Full non-neutral Arrow's Impossibility Theorem
  intro n f g h hf0 hf1 hg0 hg1 hh0 hh1 hnocyc
  have hcyc_eq : ∀ (u v w : (Fin n → Bool) → Bool),
      v (fun _ => false) = false → v (fun _ => true) = true →
      (∀ p : Fin n → Fin 6,
        ¬(u (fun i => voteX (p i)) = v (fun i => voteY (p i)) ∧
          v (fun i => voteY (p i)) = w (fun i => voteZ (p i)))) →
      ∀ x : Fin n → Bool, u x = !(w (fun i => !(x i))) := by
    intro u v w hv0 hv1 hnc x
    let b := u x
    let p : Fin n → Fin 6 := fun i =>
      match x i, b with
      | false, false => 0
      | true, false => 3
      | false, true => 1
      | true, true => 5
    have hpx : (fun i => voteX (p i)) = x := funext fun i => by
      cases hx : x i <;> cases hb : b <;> simp [p, hx, hb, voteX]
    have hpy : (fun i => voteY (p i)) = fun _ => b := funext fun i => by
      cases hx : x i <;> cases hb : b <;> simp [p, hx, hb, voteY]
    have hpz : (fun i => voteZ (p i)) = fun i => !(x i) := funext fun i => by
      cases hx : x i <;> cases hb : b <;> simp [p, hx, hb, voteZ]
    have hvb : v (fun _ => b) = b := by cases hb : b <;> [exact hv0; exact hv1]
    have hne := hnc p
    rw [hpx, hpy, hpz, hvb] at hne
    have hwb : w (fun i => !(x i)) ≠ b := fun heq => hne ⟨rfl, heq.symm⟩
    change b = !(w (fun i => !(x i)))
    cases hw : w (fun i => !(x i)) <;> cases hb : b <;> simp_all
  have hnc_ghf : ∀ p : Fin n → Fin 6,
      ¬(g (fun i => voteX (p i)) = h (fun i => voteY (p i)) ∧
        h (fun i => voteY (p i)) = f (fun i => voteZ (p i))) := fun p hbad => by
    have := hnocyc (fun i => rotR (p i))
    have hx : (fun i => voteX (rotR (p i))) = fun i => voteZ (p i) :=
      funext fun i => (rotR_spec _).1
    have hy : (fun i => voteY (rotR (p i))) = fun i => voteX (p i) :=
      funext fun i => (rotR_spec _).2.1
    have hz : (fun i => voteZ (rotR (p i))) = fun i => voteY (p i) :=
      funext fun i => (rotR_spec _).2.2
    rw [hx, hy, hz] at this
    exact this ⟨hbad.2.symm.trans hbad.1.symm, hbad.1⟩
  have hnc_hfg : ∀ p : Fin n → Fin 6,
      ¬(h (fun i => voteX (p i)) = f (fun i => voteY (p i)) ∧
        f (fun i => voteY (p i)) = g (fun i => voteZ (p i))) := fun p hbad => by
    have := hnocyc (fun i => rotR (rotR (p i)))
    have hx : (fun i => voteX (rotR (rotR (p i)))) = fun i => voteY (p i) :=
      funext fun i => by rw [(rotR_spec _).1, (rotR_spec _).2.2]
    have hy : (fun i => voteY (rotR (rotR (p i)))) = fun i => voteZ (p i) :=
      funext fun i => by rw [(rotR_spec _).2.1, (rotR_spec _).1]
    have hz : (fun i => voteZ (rotR (rotR (p i)))) = fun i => voteX (p i) :=
      funext fun i => by rw [(rotR_spec _).2.2, (rotR_spec _).2.1]
    rw [hx, hy, hz] at this
    exact this ⟨hbad.2, hbad.2.symm.trans hbad.1.symm⟩
  have h1 : ∀ x, f x = !(h (fun i => !(x i))) := hcyc_eq f g h hg0 hg1 hnocyc
  have h2 : ∀ x, g x = !(f (fun i => !(x i))) := hcyc_eq g h f hh0 hh1 hnc_ghf
  have h3 : ∀ x, h x = !(g (fun i => !(x i))) := hcyc_eq h f g hf0 hf1 hnc_hfg
  have hfg : f = g := funext fun x => by
    rw [h1 x, h3 (fun i => !(x i))]; simp
  have hgh : g = h := funext fun x => by
    rw [h2 x, h1 (fun i => !(x i))]; simp
  subst hfg; subst hgh
  have hprob0 : condorcetCycleProb f f f = 0 := by
    have hempty : (Finset.univ.filter fun p : Fin n → Fin 6 =>
        f (fun i => voteX (p i)) = f (fun i => voteY (p i)) ∧
        f (fun i => voteY (p i)) = f (fun i => voteZ (p i))) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; exact hnocyc p
    simp [condorcetCycleProb, hempty]
  rcases (hneut_iff f).mp hprob0 with ⟨i, hpos | hneg⟩
  · refine ⟨i, ⟨hpos, hpos, hpos⟩, ?_⟩
    intro j ⟨hj, _, _⟩
    by_contra hji
    have heq := (hpos (Function.update (fun _ => false) i true)).symm.trans
      (hj (Function.update (fun _ => false) i true))
    simp [Function.update_of_ne hji] at heq
  · exfalso; have := hneg (fun _ => false); rw [hf0] at this; cases this

/-! ### Section 4: Concrete Witnesses -/

/-- 3-voter majority function (`true` iff at least 2 of 3 inputs are `true`). -/
def maj3 (x : Fin 3 → Bool) : Bool :=
  (x 0 && x 1) || (x 1 && x 2) || (x 0 && x 2)

/-- 3-voter parity function (`xor` of all 3 bits). -/
def parity3 (x : Fin 3 → Bool) : Bool :=
  xor (xor (x 0) (x 1)) (x 2)

/-- 2-input AND function. -/
def and2 (x : Fin 2 → Bool) : Bool := x 0 && x 1

/-- 2-input OR function. -/
def or2 (x : Fin 2 → Bool) : Bool := x 0 || x 1

/-- **Theorem 4 (`boolean_fourier_arrow_a51_witness`)**:
1. `Maj_3`: exact `bInf = 1/2`, `I[Maj_3] = 3/2 > 1 = Var`, `Stab_{1/3}(Maj_3) = 7/27`, and exact
   Condorcet paradox probability **`1/18`** hitting Kalai's `(2/9) W_{≥2}` bound tightly!
2. `Parity_3`: exact `I = 3`, `Stab_{1/3} = 1/27`, and `Pr[cycle] = 2/9` (tight global min).
3. `AND_2` small-set expansion: `μ = 1/4`, `Stab_{1/3}(AND_2) = 1/9 ≤ 1/8 = μ^{3/2}`.
4. Explicit 2-voter unanimous `(AND_2, AND_2, OR_2)` profile producing a Condorcet cycle! -/
theorem boolean_fourier_arrow_a51_witness :
    let maj3R : (Fin 3 → Bool) → ℝ := fun x => sgnB (maj3 x)
    let par3R : (Fin 3 → Bool) → ℝ := fun x => sgnB (parity3 x)
    let Aand : Finset (Fin 2 → Bool) := Finset.univ.filter fun x => and2 x = true
    let indAnd : (Fin 2 → Bool) → ℝ := fun x => if x ∈ Aand then 1 else 0
    -- (1) Maj_3 exact Fourier spectrum, influence, noise stability & 1/18 Condorcet paradox
    (bVar maj3R = 1 ∧ bTotalInf maj3R = 3 / 2 ∧
     noiseStab (1 / 3) maj3R = 7 / 27 ∧
     condorcetCycleProb maj3 maj3 maj3 = 1 / 18) ∧
    -- (2) Parity_3 hits Kalai's 2/9 bound tightly
    (bTotalInf par3R = 3 ∧ noiseStab (1 / 3) par3R = 1 / 27 ∧
     condorcetCycleProb parity3 parity3 parity3 = 2 / 9) ∧
    -- (3) AND_2 small-set expansion: 1/9 ≤ 1/8 = √((1/4)³)
    (Aand.card = 1 ∧ noiseStab (1 / 3) indAnd = 1 / 9 ∧
     noiseStab (1 / 3) indAnd ≤ Real.sqrt (((1 / 4 : ℝ) ^ 3))) ∧
    -- (4) 2-voter unanimous (AND_2, AND_2, OR_2) violates transitivity (Condorcet cycle!)
    (and2 (fun _ => false) = false ∧ and2 (fun _ => true) = true ∧
     or2 (fun _ => false) = false ∧ or2 (fun _ => true) = true ∧
     ∃ p : Fin 2 → Fin 6,
       and2 (fun i => voteX (p i)) = and2 (fun i => voteY (p i)) ∧
       and2 (fun i => voteY (p i)) = or2 (fun i => voteZ (p i))) := by
  intro maj3R par3R Aand indAnd
  have huniv3 : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have huniv2 : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hsum3 : ∀ F : Finset (Fin 3) → ℝ,
      ∑ S : Finset (Fin 3), F S =
        F ∅ + F {0} + F {1} + F {2} + F {0, 1} + F {0, 2} + F {1, 2} + F {0, 1, 2} := fun F => by
    rw [huniv3]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; ring
  have hsum2 : ∀ F : Finset (Fin 2) → ℝ,
      ∑ S : Finset (Fin 2), F S = F ∅ + F {0} + F {1} + F {0, 1} := fun F => by
    rw [huniv2]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; ring
  let cMaj : Finset (Fin 3) → ℝ := fun S =>
    if S = {0} ∨ S = {1} ∨ S = {2} then 1 / 2
    else if S = {0, 1, 2} then -1 / 2 else 0
  have hc0 : cMaj ∅ = 0 := by
    have h1 : ¬((∅ : Finset (Fin 3)) = {0} ∨ (∅ : Finset (Fin 3)) = {1} ∨
        (∅ : Finset (Fin 3)) = {2}) := by decide
    have h2 : (∅ : Finset (Fin 3)) ≠ {0, 1, 2} := by decide
    simp only [cMaj, if_neg h1, if_neg h2]
  have hc1 : cMaj {0} = 1 / 2 := by simp [cMaj]
  have hc2 : cMaj {1} = 1 / 2 := by simp [cMaj]
  have hc3 : cMaj {2} = 1 / 2 := by simp [cMaj]
  have hc4 : cMaj {0, 1} = 0 := by
    have h1 : ¬(({0, 1} : Finset (Fin 3)) = {0} ∨ ({0, 1} : Finset (Fin 3)) = {1} ∨
        ({0, 1} : Finset (Fin 3)) = {2}) := by decide
    have h2 : ({0, 1} : Finset (Fin 3)) ≠ {0, 1, 2} := by decide
    simp only [cMaj, if_neg h1, if_neg h2]
  have hc5 : cMaj {0, 2} = 0 := by
    have h1 : ¬(({0, 2} : Finset (Fin 3)) = {0} ∨ ({0, 2} : Finset (Fin 3)) = {1} ∨
        ({0, 2} : Finset (Fin 3)) = {2}) := by decide
    have h2 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1, 2} := by decide
    simp only [cMaj, if_neg h1, if_neg h2]
  have hc6 : cMaj {1, 2} = 0 := by
    have h1 : ¬(({1, 2} : Finset (Fin 3)) = {0} ∨ ({1, 2} : Finset (Fin 3)) = {1} ∨
        ({1, 2} : Finset (Fin 3)) = {2}) := by decide
    have h2 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1, 2} := by decide
    simp only [cMaj, if_neg h1, if_neg h2]
  have hc7 : cMaj {0, 1, 2} = -1 / 2 := by
    have h1 : ¬(({0, 1, 2} : Finset (Fin 3)) = {0} ∨ ({0, 1, 2} : Finset (Fin 3)) = {1} ∨
        ({0, 1, 2} : Finset (Fin 3)) = {2}) := by decide
    simp only [cMaj, if_neg h1, ↓reduceIte]
  have hcard012 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  have hmaj_exp : maj3R = fun x => ∑ S : Finset (Fin 3), cMaj S * walsh S x := by
    funext x
    rw [hsum3, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
    simp only [maj3R, walsh, Finset.prod_singleton,
      Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)))]
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      simp [maj3, h0, h1, h2, sgnB] <;> norm_num
  have hmaj_hat : ∀ S : Finset (Fin 3), bHat maj3R S = cMaj S := fun S => by
    rw [bHat, hmaj_exp, bInner_fourier_sum]
  have hpar_exp : par3R = walsh ({0, 1, 2} : Finset (Fin 3)) := by
    funext x
    simp only [par3R, parity3, walsh, sgnB_xor,
      Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.prod_singleton]; ring
  have hpar_hat : ∀ S : Finset (Fin 3), bHat par3R S = if S = {0, 1, 2} then 1 else 0 := fun S => by
    rw [bHat, hpar_exp, bInner_walsh]
    by_cases h : S = {0, 1, 2} <;> simp [h, eq_comm]
  let cAnd : Finset (Fin 2) → ℝ := fun S => if S.card % 2 = 0 then 1 / 4 else -1 / 4
  have hand_exp : indAnd = fun x => ∑ S : Finset (Fin 2), cAnd S * walsh S x := by
    funext x; rw [hsum2]
    have hmem : x ∈ Aand ↔ x 0 = true ∧ x 1 = true := by simp [Aand, and2]
    simp only [indAnd, hmem, cAnd, walsh,
      Finset.card_empty, Finset.card_singleton, Finset.card_pair (by decide : (0 : Fin 2) ≠ 1),
      Finset.prod_empty, Finset.prod_singleton,
      Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h1, sgnB] <;> norm_num
  have hand_hat : ∀ S : Finset (Fin 2), bHat indAnd S = cAnd S := fun S => by
    rw [bHat, hand_exp, bInner_fourier_sum]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [boolean_fourier_parseval_and_poincare.2.2.1 maj3R]
      simp only [hmaj_hat]
      have hfull : ∑ S : Finset (Fin 3), cMaj S ^ 2 = 1 := by
        rw [hsum3, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]; norm_num
      have hsp := Finset.add_sum_erase Finset.univ (fun S : Finset (Fin 3) => cMaj S ^ 2)
        (Finset.mem_univ ∅)
      dsimp only at hsp
      rw [hfull, hc0] at hsp; linarith
    · rw [boolean_fourier_parseval_and_poincare.2.2.2.2.2.1 maj3R]
      simp only [hmaj_hat]
      rw [hsum3, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hcard012]
      simp only [Finset.card_singleton]; norm_num
    · rw [noise_stability_and_bonami_hypercontractivity.2.2.1 (1 / 3) maj3R]
      simp only [hmaj_hat]
      rw [hsum3, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hcard012]
      simp only [Finset.card_singleton]; norm_num
    · rw [(kalai_arrow_impossibility_theorem.2.1 maj3).1]
      change (3 / 4 : ℝ) * ∑ S : Finset (Fin 3),
        ((1 / 3 : ℝ) + (-1 / 3 : ℝ) ^ S.card) * bHat maj3R S ^ 2 = 1 / 18
      simp only [hmaj_hat]
      rw [hsum3, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hcard012]
      simp only [Finset.card_singleton]; norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [boolean_fourier_parseval_and_poincare.2.2.2.2.2.1 par3R]
      simp only [hpar_hat]; rw [hsum3]
      simp [show (∅ : Finset (Fin 3)) ≠ {0, 1, 2} by decide,
        show ({0} : Finset (Fin 3)) ≠ {0, 1, 2} by decide,
        show ({1} : Finset (Fin 3)) ≠ {0, 1, 2} by decide,
        show ({2} : Finset (Fin 3)) ≠ {0, 1, 2} by decide,
        show ({0, 1} : Finset (Fin 3)) ≠ {0, 1, 2} by decide,
        show ({0, 2} : Finset (Fin 3)) ≠ {0, 1, 2} by decide,
        show ({1, 2} : Finset (Fin 3)) ≠ {0, 1, 2} by decide, hcard012]
    · rw [noise_stability_and_bonami_hypercontractivity.2.2.1 (1 / 3) par3R]
      simp only [hpar_hat]; rw [hsum3]
      simp [show (∅ : Finset (Fin 3)) ≠ {0, 1, 2} by decide,
        show ({0} : Finset (Fin 3)) ≠ {0, 1, 2} by decide,
        show ({1} : Finset (Fin 3)) ≠ {0, 1, 2} by decide,
        show ({2} : Finset (Fin 3)) ≠ {0, 1, 2} by decide,
        show ({0, 1} : Finset (Fin 3)) ≠ {0, 1, 2} by decide,
        show ({0, 2} : Finset (Fin 3)) ≠ {0, 1, 2} by decide,
        show ({1, 2} : Finset (Fin 3)) ≠ {0, 1, 2} by decide, hcard012]; norm_num
    · rw [(kalai_arrow_impossibility_theorem.2.1 parity3).1]
      change (3 / 4 : ℝ) * ∑ S : Finset (Fin 3),
        ((1 / 3 : ℝ) + (-1 / 3 : ℝ) ^ S.card) * bHat par3R S ^ 2 = 2 / 9
      simp only [hpar_hat]; rw [hsum3]
      simp [show (∅ : Finset (Fin 3)) ≠ {0, 1, 2} by decide,
        show ({0} : Finset (Fin 3)) ≠ {0, 1, 2} by decide,
        show ({1} : Finset (Fin 3)) ≠ {0, 1, 2} by decide,
        show ({2} : Finset (Fin 3)) ≠ {0, 1, 2} by decide,
        show ({0, 1} : Finset (Fin 3)) ≠ {0, 1, 2} by decide,
        show ({0, 2} : Finset (Fin 3)) ≠ {0, 1, 2} by decide,
        show ({1, 2} : Finset (Fin 3)) ≠ {0, 1, 2} by decide, hcard012]; norm_num
  · have hstab_and : noiseStab (1 / 3) indAnd = 1 / 9 := by
      rw [noise_stability_and_bonami_hypercontractivity.2.2.1 (1 / 3) indAnd]
      simp only [hand_hat]; rw [hsum2]
      simp [cAnd, Finset.card_pair (by decide : (0 : Fin 2) ≠ 1)]; norm_num
    exact ⟨by decide, hstab_and, by rw [hstab_and]; exact Real.le_sqrt_of_sq_le (by norm_num)⟩
  · refine ⟨by decide, by decide, by decide, by decide, ⟨![3, 4], by decide⟩⟩

end TheoryLab.NNSubRiemannian.A51
