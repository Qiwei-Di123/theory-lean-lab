import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# A47 (`A-13` | NEW Level-2 Frontier: Spectral Graph Theory, Expanders & Electrical Flows)

Opens brand-new Level-2 frontier **`A-13`** (spectral graph theory, expander mixing, spectral
lower bounds, electrical networks, and effective-resistance geometry — **220th Lean file**):

1. **Expander Mixing Lemma, Hoffman Ratio Bound & Finite-Diameter Alon–Boppana
   (`expander_mixing_and_alon_boppana`)**:
   - **Expander Mixing Lemma (sharp two-sided & one-sided forms)** for any symmetric `d`-regular
     matrix `A : Matrix (Fin n) (Fin n) ℝ` (`0 < n`):
     `|e(S, T) - (d / n) |S| |T|| ≤ λ √(|S| |T| (1 - |S| / n) (1 - |T| / n))`
     where `λ` bounds `|⟪z, A z⟫| / ‖z‖²` on `𝟏⊥` (i.e., `λ = max(λ₂, |λ_min|)`; proved via
     4-line polarization — **and** we explicitly note/prove on bipartite `K_{3,3}` that replacing
     `λ` by `λ₂ = 0` is FALSE!). Plus the one-sided `S = T` bound using only `λ₂`.
   - **Hoffman Independent-Set Ratio Bound**: for any independent set `S` (`∀ u v ∈ S, A u v = 0`),
     `|S| ≤ n (-λ_min) / (d - λ_min)`, plus the automatic trace bound `λ_min ≤ -d / (n - 1) < 0`
     for loopless graphs (`n ≥ 2, d > 0`).
   - **Finite-Diameter Alon–Boppana Lower Bound (Nilli 1991)**: for any simple `d`-regular graph
     (`d ≥ 2`) containing two vertices `u₀, v₀` at graph distance `≥ 2r + 2` (`r ≥ 1`), constructs
     the exact radial test function `g = f₁ - c f₂ ⊥ 𝟏` on disjoint BFS balls `B(u₀, r)` and
     `B(v₀, r)` (`f(0) = f(1) = 1`, `f(k) = (d - 1)^{-(k-1)/2}` for `1 ≤ k ≤ r`), proves layer
     mass monotonicity `a_{k+1} ≤ a_k`, and proves
     `λ₂ ≥ 2 √(d - 1) - (2 √(d - 1) - 1) / r`!

2. **Laplacian Pseudoinverse, Effective Resistance Metric, Thomson, Rayleigh & Foster's Theorem
   (`effective_resistance_and_foster_theorem`)**:
   - For ANY symmetric nonnegative loopless weighted graph `W : Matrix (Fin n) (Fin n) ℝ` (zero
     connectivity assumption!): constructs the exact spectral Moore–Penrose pseudoinverse `L⁺` of
     `L = diag(deg) - W` via `Matrix.IsHermitian.spectral_theorem`, proving symmetry, PSDness,
     `L L⁺ = L⁺ L`, `L L⁺ L = L`, `L⁺ L L⁺ = L⁺`, uniqueness, and `trace(L L⁺) = n - c` where
     `c` is the exact number of connected components (equivalence classes of `ReflTransGen`).
   - **Effective Resistance `R_eff(u, v) = (e_u - e_v)ᵀ L⁺ (e_u - e_v)`**: symmetry, nonnegativity,
     strict metric definiteness `R_eff(u, v) = 0 ↔ u = v` on each connected component, exact
     harmonic maximum principle `φ_v ≤ φ_x ≤ φ_u`, and the **triangle inequality**
     `R_eff(u, w) ≤ R_eff(u, v) + R_eff(v, w)` within every connected component!
   - **Thomson's Dirichlet Energy Minimization Principle**: exact Pythagorean excess-energy identity
     showing the Ohm's-law current `f*_{uv} = W_{uv}(φ_u - φ_v)` uniquely minimizes dissipated
     power among all skew-symmetric unit `s-t` flows, achieving exact minimum `R_eff(s, t)`.
   - **Rayleigh's Monotonicity Law**: increasing edge weights (`W₁ ≤ W₂`) cannot increase `R_eff`
     between any two vertices in the same component of `W₁`.
   - **Foster's Theorem**: `½ ∑_{u, v} W_{uv} R_eff(u, v) = trace(L L⁺) = n - c`!

3. **Concrete Graph Witnesses (`spectral_graph_a47_witness`)**:
   - Complete graph `K_n` (general `n ≥ 2`): exact `L⁺ = (1/n²) L`, `R_eff(u, v) = 2/n` (`u ≠ v`),
     Foster sum `= n - 1`, spectral bound `λ = 1`, Hoffman `α(K_n) ≤ 1`.
   - Cycle `C_4`: exact `L⁺`, `R_eff(0, 1) = 3/4`, `R_eff(0, 2) = 1`, Foster `= 3`, bipartite
     eigenvalue `-2`.
   - Bipartite `K_{3,3}`: exact `L⁺`, `R_eff(0, 3) = 5/9`, Foster `= 5`, **exact EML equality**
     `|9 - 9/2| = 9/2 = 3 · √(3·3·(1/2)·(1/2))`, and concrete refutation showing `λ₂ = 0` fails
     (`9/2 > 0`)!
-/

open scoped BigOperators Matrix

namespace TheoryLab.NNSubRiemannian.A47

/-! ### 0. Quadratic Forms, Regular Graphs & BFS Graph Distance -/

/-- Matrix quadratic/bilinear form `⟪x, M y⟫ = ∑ u, ∑ v, x u * M u v * y v`. -/
def quadBilin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ u : Fin n, ∑ v : Fin n, x u * M u v * y v

/-- Euclidean squared norm `∑ u, (x u)^2`. -/
def normSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ u : Fin n, (x u) ^ 2

/-- Cross edge weight `e(S, T) = ∑_{u ∈ S} ∑_{v ∈ T} A u v`. -/
def edgeWeight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (S T : Finset (Fin n)) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ T, A u v

/-- Centered indicator vector `1_S - (|S| / n) 𝟏`. -/
noncomputable def centeredInd {n : ℕ} (S : Finset (Fin n)) (u : Fin n) : ℝ :=
  (if u ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (n : ℝ)

/-- Symmetric `d`-regular weighted adjacency matrix. -/
def IsRegularAdj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) : Prop :=
  (∀ u v, A u v = A v u) ∧ (∀ u, ∑ v : Fin n, A u v = d)

/-- Simple unweighted loopless `d`-regular graph adjacency matrix. -/
def IsSimpleRegular {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : ℕ) : Prop :=
  (∀ u v, A u v = A v u) ∧
  (∀ u, A u u = 0) ∧
  (∀ u v, A u v = 0 ∨ A u v = 1) ∧
  (∀ u, ∑ v : Fin n, A u v = (d : ℝ))

/-- Nonnegative symmetric loopless weighted graph. -/
def IsWeightedGraph {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ u v, W u v = W v u) ∧ (∀ u, W u u = 0) ∧ (∀ u v, 0 ≤ W u v)

/-- Standard basis vector `e_u : Fin n → ℝ`. -/
def stdBasis {n : ℕ} (u : Fin n) : Fin n → ℝ :=
  fun x => if x = u then 1 else 0

/-- Graph Laplacian `L = diag(deg) - W`. -/
def graphLap {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun u => ∑ v : Fin n, W u v) - W

/-- Exact walk of length `k` in a simple graph `A`. -/
def adjWalk {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, adjWalk A k u w ∧ A w v = 1

/-- Graph distance `dist(u, v) ≤ k`. -/
def distLe {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (u v : Fin n) : Prop :=
  ∃ j ≤ k, adjWalk A j u v

/-- Exact BFS distance layer `S_k(c) = {u | dist(c, u) = k}`. -/
noncomputable def bfsLayer {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n) (k : ℕ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun u => distLe A k c u ∧ (k = 0 ∨ ¬ distLe A (k - 1) c u))

/-- Closed BFS ball `B(c, r) = {u | dist(c, u) ≤ r}`. -/
noncomputable def bfsBall {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n) (r : ℕ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun u => distLe A r c u)

/-- Nilli (1991) radial weight: `f(0) = f(1) = 1`, `f(k) = q^{-(k-1)}` for `k ≥ 1`. -/
noncomputable def radWeight (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => q⁻¹ ^ k

/-- Nilli test function centered at `c` with radius `r` and parameter `q = √(d - 1)`. -/
noncomputable def nilliVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n) (r : ℕ)
    (q : ℝ) (u : Fin n) : ℝ :=
  ∑ k ∈ Finset.range (r + 1), if u ∈ bfsLayer A c k then radWeight q k else 0

lemma quadBilin_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ u v, M u v = M v u) (x y : Fin n → ℝ) :
    quadBilin M x y = quadBilin M y x := by
  unfold quadBilin
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [hM u v]; ring

lemma quadBilin_add_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x y z : Fin n → ℝ) :
    quadBilin M (fun u => x u + y u) z = quadBilin M x z + quadBilin M y z := by
  unfold quadBilin
  simp_rw [add_mul, Finset.sum_add_distrib]

lemma quadBilin_add_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x y z : Fin n → ℝ) :
    quadBilin M x (fun u => y u + z u) = quadBilin M x y + quadBilin M x z := by
  unfold quadBilin
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma quadBilin_smul_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x y : Fin n → ℝ) :
    quadBilin M (fun u => c * x u) y = c * quadBilin M x y := by
  unfold quadBilin
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

lemma quadBilin_smul_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x y : Fin n → ℝ) :
    quadBilin M x (fun u => c * y u) = c * quadBilin M x y := by
  unfold quadBilin
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

lemma quadBilin_sub_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x y z : Fin n → ℝ) :
    quadBilin M (fun u => x u - y u) z = quadBilin M x z - quadBilin M y z := by
  unfold quadBilin
  simp_rw [sub_mul, Finset.sum_sub_distrib]

lemma quadBilin_sub_right {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x y z : Fin n → ℝ) :
    quadBilin M x (fun u => y u - z u) = quadBilin M x y - quadBilin M x z := by
  unfold quadBilin
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma quadBilin_eq_dotProduct_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    quadBilin M x y = dotProduct x (M *ᵥ y) := by
  simp only [quadBilin, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

lemma sum_centeredInd {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) :
    ∑ u : Fin n, centeredInd S u = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold centeredInd
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  field_simp [hn']
  ring

lemma normSq_centeredInd {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) :
    normSq (centeredInd S) = (S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold normSq centeredInd
  have hexp : ∀ u : Fin n,
      ((if u ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (n : ℝ)) ^ 2 =
        (if u ∈ S then (1 : ℝ) else 0) -
          2 * ((S.card : ℝ) / (n : ℝ)) * (if u ∈ S then (1 : ℝ) else 0) +
          ((S.card : ℝ) / (n : ℝ)) ^ 2 := by
    intro u; by_cases hu : u ∈ S <;> simp [hu] <;> ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hn']
  ring

lemma quadBilin_centeredInd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {d : ℝ}
    (hn : 0 < n) (hreg : IsRegularAdj A d) (S T : Finset (Fin n)) :
    quadBilin A (centeredInd S) (centeredInd T) =
      edgeWeight A S T - (d / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcol : ∀ v : Fin n, ∑ u : Fin n, A u v = d := fun v => by
    calc ∑ u : Fin n, A u v = ∑ u : Fin n, A v u := by
            refine Finset.sum_congr rfl fun u _ => hreg.1 u v
      _ = d := hreg.2 v
  have htot : ∑ u : Fin n, ∑ v : Fin n, A u v = (n : ℝ) * d := by
    simp_rw [hreg.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : quadBilin A (fun u => if u ∈ S then (1 : ℝ) else 0)
      (fun v => if v ∈ T then (1 : ℝ) else 0) = edgeWeight A S T := by
    unfold quadBilin edgeWeight
    have hinner : ∀ u : Fin n,
        ∑ v : Fin n, (if u ∈ S then (1 : ℝ) else 0) * A u v * (if v ∈ T then (1 : ℝ) else 0) =
          if u ∈ S then ∑ v ∈ T, A u v else 0 := by
      intro u
      by_cases hu : u ∈ S
      · simp [hu]
      · simp [hu]
    simp_rw [hinner]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have h2 : quadBilin A (fun u => if u ∈ S then (1 : ℝ) else 0) (fun _ => (1 : ℝ)) =
      (S.card : ℝ) * d := by
    unfold quadBilin
    have : ∀ u : Fin n, ∑ v : Fin n, (if u ∈ S then (1 : ℝ) else 0) * A u v * 1 =
        if u ∈ S then d else 0 := by
      intro u
      by_cases hu : u ∈ S
      · simp [hu, hreg.2 u]
      · simp [hu]
    simp_rw [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have h3 : quadBilin A (fun _ => (1 : ℝ)) (fun v => if v ∈ T then (1 : ℝ) else 0) =
      (T.card : ℝ) * d := by
    unfold quadBilin
    rw [Finset.sum_comm]
    have : ∀ v : Fin n, ∑ u : Fin n, 1 * A u v * (if v ∈ T then (1 : ℝ) else 0) =
        if v ∈ T then d else 0 := by
      intro v
      by_cases hv : v ∈ T
      · simp [hv, hcol v]
      · simp [hv]
    simp_rw [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have h4 : quadBilin A (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) = (n : ℝ) * d := by
    unfold quadBilin
    simpa using htot
  have hcS : centeredInd S =
      fun u => (if u ∈ S then (1 : ℝ) else 0) - ((S.card : ℝ) / (n : ℝ)) * 1 := by
    ext u; simp [centeredInd]
  have hcT : centeredInd T =
      fun v => (if v ∈ T then (1 : ℝ) else 0) - ((T.card : ℝ) / (n : ℝ)) * 1 := by
    ext v; simp [centeredInd]
  rw [hcS, hcT, quadBilin_sub_left, quadBilin_sub_right, quadBilin_sub_right,
    quadBilin_smul_left, quadBilin_smul_right, quadBilin_smul_left, quadBilin_smul_right,
    h1, h2, h3, h4]
  field_simp [hn']
  ring

/-! ### 1. Exact Regular-Graph Dirichlet Identity & BFS Layer Machinery -/

lemma regular_dirichlet_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {d : ℝ}
    (hreg : IsRegularAdj A d) (f : Fin n → ℝ) :
    (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, A u v * (f u - f v) ^ 2 =
      d * normSq f - quadBilin A f f := by
  have hcol : ∀ v : Fin n, ∑ u : Fin n, A u v = d := fun v => by
    calc ∑ u : Fin n, A u v = ∑ u : Fin n, A v u :=
            Finset.sum_congr rfl fun u _ => hreg.1 u v
      _ = d := hreg.2 v
  have hexp : ∀ u v : Fin n,
      A u v * (f u - f v) ^ 2 =
        A u v * (f u) ^ 2 - 2 * (f u * A u v * f v) + A u v * (f v) ^ 2 := by
    intro u v; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hs1 : ∑ u : Fin n, ∑ v : Fin n, A u v * (f u) ^ 2 = d * normSq f := by
    unfold normSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_mul, hreg.2 u]
  have hs2 : ∑ u : Fin n, ∑ v : Fin n, A u v * (f v) ^ 2 = d * normSq f := by
    rw [Finset.sum_comm]
    unfold normSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_mul, hcol v]
  rw [hs1, hs2]
  unfold quadBilin
  ring

lemma adjWalk_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hAsym : ∀ u v, A u v = A v u) :
    ∀ k u v, adjWalk A k u v → adjWalk A k v u
  | 0, u, v, h => h.symm
  | k + 1, u, v, ⟨w, hw, hwu⟩ => by
    have hprev : adjWalk A k w u := adjWalk_symm hAsym k u w hw
    -- Prepend edge `v - w` to walk `w - u`
    suffices ∀ m x y z, A x y = 1 → adjWalk A m y z → adjWalk A (m + 1) x z from
      this k v w u (by rwa [hAsym]) hprev
    intro m; induction m with
    | zero =>
      intro x y z hxy hyz; subst hyz; exact ⟨x, rfl, hxy⟩
    | succ m ih =>
      intro x y z hxy ⟨t, hyt, htz⟩
      exact ⟨t, ih x y t hxy hyt, htz⟩

lemma adjWalk_trans {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    ∀ j k u v w, adjWalk A j u v → adjWalk A k v w → adjWalk A (j + k) u w
  | j, 0, u, v, w, h1, h2 => by subst h2; simpa using h1
  | j, k + 1, u, v, w, h1, ⟨t, h2, h3⟩ =>
    ⟨t, adjWalk_trans j k u v t h1 h2, h3⟩

lemma distLe_mono {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {k m : ℕ} (hkm : k ≤ m)
    {u v : Fin n} (h : distLe A k u v) : distLe A m u v :=
  let ⟨j, hj, hw⟩ := h
  ⟨j, le_trans hj hkm, hw⟩

lemma distLe_step {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {k : ℕ} {u v w : Fin n}
    (h : distLe A k u v) (hvw : A v w = 1) : distLe A (k + 1) u w :=
  let ⟨j, hj, hw⟩ := h
  ⟨j + 1, Nat.succ_le_succ hj, ⟨v, hw, hvw⟩⟩

lemma distLe_trans {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {j k : ℕ} {u v w : Fin n}
    (h1 : distLe A j u v) (h2 : distLe A k v w) : distLe A (j + k) u w :=
  let ⟨a, ha, hwa⟩ := h1
  let ⟨b, hb, hwb⟩ := h2
  ⟨a + b, Nat.add_le_add ha hb, adjWalk_trans a b u v w hwa hwb⟩

lemma distLe_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hAsym : ∀ u v, A u v = A v u)
    {k : ℕ} {u v : Fin n} (h : distLe A k u v) : distLe A k v u :=
  let ⟨j, hj, hw⟩ := h
  ⟨j, hj, adjWalk_symm hAsym j u v hw⟩

lemma mem_bfsLayer_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c u : Fin n} {k : ℕ} :
    u ∈ bfsLayer A c k ↔ distLe A k c u ∧ (k = 0 ∨ ¬ distLe A (k - 1) c u) := by
  classical
  simp [bfsLayer]

lemma mem_bfsBall_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c u : Fin n} {r : ℕ} :
    u ∈ bfsBall A c r ↔ distLe A r c u := by
  classical
  simp [bfsBall]

lemma bfsLayer_disjoint {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c : Fin n} {j k : ℕ}
    (hjk : j ≠ k) : Disjoint (bfsLayer A c j) (bfsLayer A c k) := by
  rw [Finset.disjoint_left]
  intro u hj hk
  rw [mem_bfsLayer_iff] at hj hk
  rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
  · rcases hk.2 with rfl | hnot
    · omega
    · exact hnot (distLe_mono (by omega) hj.1)
  · rcases hj.2 with rfl | hnot
    · omega
    · exact hnot (distLe_mono (by omega) hk.1)

lemma exists_unique_bfsLayer_of_mem_ball {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c u : Fin n}
    {r : ℕ} (hu : u ∈ bfsBall A c r) :
    ∃ k < r + 1, u ∈ bfsLayer A c k := by
  classical
  rw [mem_bfsBall_iff] at hu
  let P : ℕ → Prop := fun k => distLe A k c u
  have hex : ∃ k, P k := ⟨r, hu⟩
  let k0 := Nat.find hex
  have hk0 : distLe A k0 c u := Nat.find_spec hex
  have hk0_le : k0 ≤ r := Nat.find_min' hex hu
  refine ⟨k0, Nat.lt_succ_of_le hk0_le, ?_⟩
  rw [mem_bfsLayer_iff]
  refine ⟨hk0, ?_⟩
  by_cases h0 : k0 = 0
  · exact Or.inl h0
  · right
    exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos)

lemma bfsLayer_exists_prev_neighbor {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {c u : Fin n} {k : ℕ} (hu : u ∈ bfsLayer A c (k + 1)) :
    ∃ w ∈ bfsLayer A c k, A w u = 1 := by
  rw [mem_bfsLayer_iff] at hu
  obtain ⟨⟨j, hj, hw⟩, hnot⟩ := hu
  have hnotk : ¬ distLe A k c u := by
    rcases hnot with h | h
    · omega
    · simpa using h
  have hjeq : j = k + 1 := by
    by_contra hne
    have : j ≤ k := by omega
    exact hnotk ⟨j, this, hw⟩
  subst hjeq
  obtain ⟨w, hcw, hwu⟩ := hw
  refine ⟨w, ?_, hwu⟩
  rw [mem_bfsLayer_iff]
  refine ⟨⟨k, le_refl k, hcw⟩, ?_⟩
  by_cases hk0 : k = 0
  · exact Or.inl hk0
  · right
    intro hprev
    have hstep : distLe A ((k - 1) + 1) c u := distLe_step hprev hwu
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at hstep
    exact hnotk hstep

lemma nilliVec_eq_of_mem_layer {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c u : Fin n}
    {r k : ℕ} {q : ℝ} (hk : k < r + 1) (hu : u ∈ bfsLayer A c k) :
    nilliVec A c r q u = radWeight q k := by
  unfold nilliVec
  rw [Finset.sum_eq_single k]
  · simp [hu]
  · intro j _ hjk
    have hnd : u ∉ bfsLayer A c j :=
      Finset.disjoint_left.mp (bfsLayer_disjoint (Ne.symm hjk)) hu
    simp [hnd]
  · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot

lemma nilliVec_eq_zero_of_not_mem_ball {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c u : Fin n}
    {r : ℕ} {q : ℝ} (hu : u ∉ bfsBall A c r) :
    nilliVec A c r q u = 0 := by
  unfold nilliVec
  refine Finset.sum_eq_zero fun k hk => ?_
  have hnot : u ∉ bfsLayer A c k := by
    intro hmem
    rw [mem_bfsLayer_iff] at hmem
    have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    exact hu (mem_bfsBall_iff.mpr (distLe_mono hkr hmem.1))
  simp [hnot]

lemma nilliVec_center {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c : Fin n} {r : ℕ} {q : ℝ} :
    nilliVec A c r q c = 1 := by
  have hc : c ∈ bfsLayer A c 0 := by
    rw [mem_bfsLayer_iff]
    exact ⟨⟨0, le_refl 0, rfl⟩, Or.inl rfl⟩
  simpa [radWeight] using nilliVec_eq_of_mem_layer (r := r) (k := 0) (q := q) (Nat.zero_lt_succ r) hc

lemma nilliVec_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c u : Fin n}
    {r : ℕ} {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ nilliVec A c r q u := by
  unfold nilliVec
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · cases k <;> simp [radWeight] <;> positivity
  · norm_num

lemma nilli_ball_dirichlet_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {d r : ℕ}
    (hG : IsSimpleRegular A d) (hd : 2 ≤ d) (hr : 1 ≤ r) (c : Fin n) :
    let q := Real.sqrt ((d : ℝ) - 1)
    let f := nilliVec A c r q
    (d : ℝ) * normSq f - quadBilin A f f ≤
      ((d : ℝ) - 2 * q + (2 * q - 1) / (r : ℝ)) * normSq f := by
  classical
  intro q f
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd1_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hd1_pos
  have hq_ge1 : 1 ≤ q := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hd1_ge1
  have hq_sq : q ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (le_of_lt hd1_pos)
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  rw [← regular_dirichlet_eq ⟨hG.1, hG.2.2.2⟩ f]
  -- Helper: degree bound excluding at least one neighbor in `bfsLayer A c (k - 1)`
  have h_out_deg : ∀ k, 1 ≤ k → k ≤ r → ∀ u ∈ bfsLayer A c k, ∀ S : Finset (Fin n),
      Disjoint S (bfsLayer A c (k - 1)) → ∑ v ∈ S, A u v ≤ (d : ℝ) - 1 := by
    intro k hk _ u hu S hdisj
    have hu' : u ∈ bfsLayer A c ((k - 1) + 1) := by rwa [Nat.sub_add_cancel hk]
    obtain ⟨w, hw, hwu⟩ := bfsLayer_exists_prev_neighbor hu'
    have huw : A u w = 1 := by rwa [hG.1]
    have hnot : w ∉ S := Finset.disjoint_right.mp hdisj hw
    have hsum_le : ∑ v ∈ S, A u v + A u w ≤ ∑ v : Fin n, A u v := by
      have hsub : insert w S ⊆ Finset.univ := Finset.subset_univ _
      have hnn : ∀ v ∈ Finset.univ, 0 ≤ A u v := fun v _ => by
        rcases hG.2.2.1 u v with h0 | h1 <;> linarith
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v hv _ => hnn v hv)
      rwa [Finset.sum_insert hnot, add_comm] at this
    rw [hG.2.2.2 u, huw] at hsum_le
    linarith
  -- Helper: layer size ratio `|S_{k+1}| ≤ (d - 1) * |S_k|` for `1 ≤ k`
  have h_layer_card : ∀ k, 1 ≤ k → k < r →
      ((bfsLayer A c (k + 1)).card : ℝ) ≤ ((d : ℝ) - 1) * ((bfsLayer A c k).card : ℝ) := by
    intro k hk hkr
    have h1 : ((bfsLayer A c (k + 1)).card : ℝ) ≤
        ∑ v ∈ bfsLayer A c (k + 1), ∑ u ∈ bfsLayer A c k, A u v := by
      rw [show ((bfsLayer A c (k + 1)).card : ℝ) = ∑ _v ∈ bfsLayer A c (k + 1), (1 : ℝ) by
        simp]
      refine Finset.sum_le_sum fun v hv => ?_
      obtain ⟨w, hw, hwv⟩ := bfsLayer_exists_prev_neighbor hv
      have hnn : ∀ u ∈ bfsLayer A c k, 0 ≤ A u v := fun u _ => by
        rcases hG.2.2.1 u v with h0 | h1 <;> linarith
      calc (1 : ℝ) = A w v := hwv.symm
        _ ≤ ∑ u ∈ bfsLayer A c k, A u v := Finset.single_le_sum hnn hw
    have h2 : ∑ v ∈ bfsLayer A c (k + 1), ∑ u ∈ bfsLayer A c k, A u v =
        ∑ u ∈ bfsLayer A c k, ∑ v ∈ bfsLayer A c (k + 1), A u v := Finset.sum_comm
    have h3 : ∑ u ∈ bfsLayer A c k, ∑ v ∈ bfsLayer A c (k + 1), A u v ≤
        ((d : ℝ) - 1) * ((bfsLayer A c k).card : ℝ) := by
      calc ∑ u ∈ bfsLayer A c k, ∑ v ∈ bfsLayer A c (k + 1), A u v
          ≤ ∑ _u ∈ bfsLayer A c k, ((d : ℝ) - 1) :=
            Finset.sum_le_sum fun u hu => h_out_deg k hk (le_of_lt hkr) u hu _
              (bfsLayer_disjoint (by omega))
        _ = ((d : ℝ) - 1) * ((bfsLayer A c k).card : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  -- Weighted layer mass `a k = |S_k| * radWeight q k ^ 2`
  let a : ℕ → ℝ := fun k => ((bfsLayer A c k).card : ℝ) * (radWeight q k) ^ 2
  have ha_step : ∀ k, 1 ≤ k → k < r → a (k + 1) ≤ a k := by
    intro k hk hkr
    dsimp [a]
    have hw_sq : (radWeight q (k + 1)) ^ 2 = (q ^ 2)⁻¹ * (radWeight q k) ^ 2 := by
      cases k with
      | zero => omega
      | succ m =>
        simp only [radWeight, pow_succ]
        field_simp [hq_ne]
    rw [hw_sq]
    have hcard := h_layer_card k hk hkr
    rw [← hq_sq] at hcard
    have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq_pos
    calc ((bfsLayer A c (k + 1)).card : ℝ) * ((q ^ 2)⁻¹ * (radWeight q k) ^ 2)
        ≤ (q ^ 2 * ((bfsLayer A c k).card : ℝ)) * ((q ^ 2)⁻¹ * (radWeight q k) ^ 2) := by
          gcongr
      _ = ((bfsLayer A c k).card : ℝ) * (radWeight q k) ^ 2 := by
          field_simp [ne_of_gt hq2_pos]
  have ha_le_r : ∀ k, 1 ≤ k → k ≤ r → a r ≤ a k := by
    intro k hk hkr
    have haux : ∀ t, k + t ≤ r → a (k + t) ≤ a k := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        calc a (k + (m + 1)) = a ((k + m) + 1) := by ring_nf
          _ ≤ a (k + m) := ha_step (k + m) (by omega) (by omega)
          _ ≤ a k := ih (by omega)
    have h := haux (r - k) (by omega)
    rwa [Nat.add_sub_cancel' hkr] at h
  -- Express `normSq f` as `∑_{k=0}^r a k`
  have hnorm : normSq f = ∑ k ∈ Finset.range (r + 1), a k := by
    unfold normSq
    have hpart : (Finset.univ.filter (fun u : Fin n => u ∈ bfsBall A c r)) =
        (Finset.range (r + 1)).biUnion (fun k => bfsLayer A c k) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      constructor
      · exact exists_unique_bfsLayer_of_mem_ball
      · rintro ⟨k, hk, hu⟩
        exact mem_bfsBall_iff.mpr (distLe_mono (by omega) (mem_bfsLayer_iff.mp hu).1)
    have hsplit : ∑ u : Fin n, (f u) ^ 2 = ∑ u ∈ bfsBall A c r, (f u) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hnot => ?_
      simp [f, nilliVec_eq_zero_of_not_mem_ball hnot]
    rw [hsplit]
    have hb_eq : bfsBall A c r = Finset.univ.filter (fun u : Fin n => u ∈ bfsBall A c r) := by
      ext u; simp
    rw [hb_eq, hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkr : k < r + 1 := Finset.mem_range.mp hk
      calc ∑ u ∈ bfsLayer A c k, (f u) ^ 2
          = ∑ _u ∈ bfsLayer A c k, (radWeight q k) ^ 2 :=
            Finset.sum_congr rfl fun u hu => by
              dsimp only [f]; rw [nilliVec_eq_of_mem_layer hkr hu]
        _ = a k := by simp [a]
    · intro j _ k _ hjk
      exact bfsLayer_disjoint hjk
  -- Bound `r * a r ≤ normSq f`
  have h_r_ar : (r : ℝ) * a r ≤ normSq f := by
    rw [hnorm]
    have hsub : Finset.Icc 1 r ⊆ Finset.range (r + 1) := by
      intro k hk; rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
    have ha_nn : ∀ k ∈ Finset.range (r + 1), 0 ≤ a k := fun k _ => by
      dsimp [a]; positivity
    calc (r : ℝ) * a r = ∑ _k ∈ Finset.Icc 1 r, a r := by
            simp [Finset.sum_const, Nat.card_Icc]
      _ ≤ ∑ k ∈ Finset.Icc 1 r, a k :=
            Finset.sum_le_sum fun k hk => by
              rw [Finset.mem_Icc] at hk; exact ha_le_r k hk.1 hk.2
      _ ≤ ∑ k ∈ Finset.range (r + 1), a k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => ha_nn k hk)
  -- Bound the Dirichlet energy by layer transitions `∑_{k=0}^{r-1} e(S_k, S_{k+1}) Δ_k² + e(S_r, B_rᶜ) f(r)²`
  let edgeTerm : Fin n → Fin n → ℝ := fun u v => A u v * (f u - f v) ^ 2
  have hdir_split : (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, edgeTerm u v =
      ∑ u : Fin n, ∑ v : Fin n, if f v < f u then edgeTerm u v else 0 := by
    have hsym : ∑ u : Fin n, ∑ v : Fin n, (if f v < f u then edgeTerm u v else 0) =
        ∑ u : Fin n, ∑ v : Fin n, (if f u < f v then edgeTerm u v else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      dsimp [edgeTerm]; rw [hG.1 u v]; congr 1; ring
    have htot : ∑ u : Fin n, ∑ v : Fin n, edgeTerm u v =
        (∑ u : Fin n, ∑ v : Fin n, if f v < f u then edgeTerm u v else 0) +
        (∑ u : Fin n, ∑ v : Fin n, if f u < f v then edgeTerm u v else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases lt_trichotomy (f v) (f u) with hlt | heq | hgt
      · simp [hlt, not_lt.mpr (le_of_lt hlt)]
      · simp [heq, edgeTerm]
      · simp [hgt, not_lt.mpr (le_of_lt hgt)]
    linarith
  change (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, edgeTerm u v ≤ _
  rw [hdir_split]
  -- Every vertex `u` with `∃ v, f v < f u` belongs to `bfsBall A c r`, so split over layers `0..r`
  have hdir_ball : ∑ u : Fin n, ∑ v : Fin n, (if f v < f u then edgeTerm u v else 0) =
      ∑ k ∈ Finset.range (r + 1), ∑ u ∈ bfsLayer A c k,
        ∑ v : Fin n, (if f v < f u then edgeTerm u v else 0) := by
    have hsub : ∑ u : Fin n, ∑ v : Fin n, (if f v < f u then edgeTerm u v else 0) =
        ∑ u ∈ bfsBall A c r, ∑ v : Fin n, (if f v < f u then edgeTerm u v else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hnot => ?_
      refine Finset.sum_eq_zero fun v _ => ?_
      have hfu : f u = 0 := nilliVec_eq_zero_of_not_mem_ball hnot
      have hfv : 0 ≤ f v := nilliVec_nonneg (le_of_lt hq_pos)
      simp [hfu, not_lt.mpr hfv]
    rw [hsub]
    have hpart : bfsBall A c r = (Finset.range (r + 1)).biUnion (fun k => bfsLayer A c k) := by
      ext u
      simp only [mem_bfsBall_iff, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · exact fun hu => exists_unique_bfsLayer_of_mem_ball (mem_bfsBall_iff.mpr hu)
      · rintro ⟨k, hk, hu⟩
        exact distLe_mono (by omega) (mem_bfsLayer_iff.mp hu).1
    rw [hpart, Finset.sum_biUnion]
    intro j _ k _ hjk
    exact bfsLayer_disjoint hjk
  rw [hdir_ball]
  -- Bound each layer's contribution
  have hlayer_bound : ∀ k ∈ Finset.range (r + 1),
      ∑ u ∈ bfsLayer A c k, ∑ v : Fin n, (if f v < f u then edgeTerm u v else 0) ≤
        if k = 0 then 0
        else if k < r then (q - 1) ^ 2 * a k
        else q ^ 2 * a r := by
    intro k hk
    have hkr : k < r + 1 := Finset.mem_range.mp hk
    -- Note: if `u ∈ layer k`, `A u v = 1`, `f v < f u`:
    --   if `k = 0`: impossible (since `v ∈ layer 0 ∪ layer 1` and `f = 1` on both!)
    --   if `1 ≤ k < r`: `v` must be in `layer (k + 1)`
    --   if `k = r`: `v` must be in `(bfsBall A c r)ᶜ`
    have h_step_mem : ∀ u ∈ bfsLayer A c k, ∀ v : Fin n,
        A u v = 1 → distLe A (k + 1) c v := by
      intro u hu v huv
      exact distLe_step (mem_bfsLayer_iff.mp hu).1 huv
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte]
      refine le_of_eq (Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v _ => ?_)
      by_cases hlt : f v < f u
      · rw [if_pos hlt]
        by_cases huv : A u v = 1
        · exfalso
          have hv1 : distLe A 1 c v := h_step_mem u hu v huv
          have hvb : v ∈ bfsBall A c r := mem_bfsBall_iff.mpr (distLe_mono hr hv1)
          obtain ⟨j, hjr, hj⟩ := exists_unique_bfsLayer_of_mem_ball hvb
          have hj_le1 : j ≤ 1 := by
            by_contra hgt
            rcases (mem_bfsLayer_iff.mp hj).2 with h0 | hnot
            · omega
            · exact hnot (distLe_mono (by omega) hv1)
          have hfu : f u = 1 := by
            simpa [radWeight] using nilliVec_eq_of_mem_layer (r := r) (k := 0) (q := q) hkr hu
          have hfv : f v = 1 := by
            dsimp only [f]
            rw [nilliVec_eq_of_mem_layer hjr hj]
            interval_cases j <;> simp [radWeight]
          linarith
        · have h0 : A u v = 0 := (hG.2.2.1 u v).resolve_right huv
          simp [edgeTerm, h0]
      · simp [hlt]
    · simp only [hk0, ↓reduceIte]
      have hrad_anti : ∀ a b, a ≤ b → radWeight q b ≤ radWeight q a := by
        intro a b hab
        have hinv_le : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq_ge1
        cases a with
        | zero =>
          cases b with
          | zero => simp [radWeight]
          | succ m =>
            simp only [radWeight]
            exact pow_le_one₀ (inv_nonneg.mpr (le_of_lt hq_pos)) hinv_le
        | succ ma =>
          cases b with
          | zero => omega
          | succ mb =>
            simp only [radWeight]
            exact pow_le_pow_of_le_one (inv_nonneg.mpr (le_of_lt hq_pos)) hinv_le (by omega)
      by_cases hkl : k < r
      · simp only [hkl, ↓reduceIte]
        have hsum_le : ∑ u ∈ bfsLayer A c k, ∑ v : Fin n, (if f v < f u then edgeTerm u v else 0) ≤
            ∑ u ∈ bfsLayer A c k,
              ∑ v ∈ bfsLayer A c (k + 1), A u v * (radWeight q k - radWeight q (k + 1)) ^ 2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hfu : f u = radWeight q k := nilliVec_eq_of_mem_layer hkr hu
          have hpt : ∀ v : Fin n, (if f v < f u then edgeTerm u v else 0) ≤
              if v ∈ bfsLayer A c (k + 1) then
                A u v * (radWeight q k - radWeight q (k + 1)) ^ 2 else 0 := by
            intro v
            by_cases hlt : f v < f u
            · rw [if_pos hlt]
              by_cases huv : A u v = 1
              · have hv1 : distLe A (k + 1) c v := h_step_mem u hu v huv
                have hvb : v ∈ bfsBall A c r := mem_bfsBall_iff.mpr (distLe_mono hkl hv1)
                obtain ⟨j, hjr, hj⟩ := exists_unique_bfsLayer_of_mem_ball hvb
                have hfv : f v = radWeight q j := nilliVec_eq_of_mem_layer hjr hj
                have hj_le : j ≤ k + 1 := by
                  by_contra hgt
                  rcases (mem_bfsLayer_iff.mp hj).2 with h0 | hnot
                  · omega
                  · exact hnot (distLe_mono (by omega) hv1)
                have hj_eq : j = k + 1 := by
                  by_contra hne
                  have : radWeight q k ≤ radWeight q j := hrad_anti j k (by omega)
                  linarith
                subst hj_eq
                simp [hj, edgeTerm, hfu, hfv]
              · have h0 : A u v = 0 := (hG.2.2.1 u v).resolve_right huv
                simp [edgeTerm, h0]
            · rw [if_neg hlt]
              split_ifs
              · rcases hG.2.2.1 u v with h0 | h1
                · simp [h0]
                · rw [h1, one_mul]; exact sq_nonneg _
              · exact le_refl 0
          calc ∑ v : Fin n, (if f v < f u then edgeTerm u v else 0)
              ≤ ∑ v : Fin n, if v ∈ bfsLayer A c (k + 1) then
                  A u v * (radWeight q k - radWeight q (k + 1)) ^ 2 else 0 :=
                Finset.sum_le_sum fun v _ => hpt v
            _ = ∑ v ∈ bfsLayer A c (k + 1),
                  A u v * (radWeight q k - radWeight q (k + 1)) ^ 2 := by
                rw [Finset.sum_ite_mem, Finset.univ_inter]
        have hdiff_sq : (radWeight q k - radWeight q (k + 1)) ^ 2 =
            (1 - q⁻¹) ^ 2 * (radWeight q k) ^ 2 := by
          cases k with
          | zero => omega
          | succ m =>
            simp only [radWeight, pow_succ]
            ring
        calc ∑ u ∈ bfsLayer A c k, ∑ v : Fin n, (if f v < f u then edgeTerm u v else 0)
            ≤ ∑ u ∈ bfsLayer A c k,
                (∑ v ∈ bfsLayer A c (k + 1), A u v) * ((1 - q⁻¹) ^ 2 * (radWeight q k) ^ 2) := by
              refine le_trans hsum_le (le_of_eq (Finset.sum_congr rfl fun u _ => ?_))
              rw [Finset.sum_mul, hdiff_sq]
          _ ≤ ∑ _u ∈ bfsLayer A c k,
                q ^ 2 * ((1 - q⁻¹) ^ 2 * (radWeight q k) ^ 2) := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hd_bd := h_out_deg k (by omega) (le_of_lt hkl) u hu (bfsLayer A c (k + 1))
                (bfsLayer_disjoint (by omega))
              rw [← hq_sq] at hd_bd
              have hnn : 0 ≤ (1 - q⁻¹) ^ 2 * (radWeight q k) ^ 2 := by positivity
              exact mul_le_mul_of_nonneg_right hd_bd hnn
          _ = (q - 1) ^ 2 * a k := by
              simp only [Finset.sum_const, nsmul_eq_mul, a]
              field_simp [hq_ne]
      · -- `k = r`
        have hkeq : k = r := by omega
        subst k
        simp only [lt_self_iff_false, ↓reduceIte]
        have hsum_le : ∑ u ∈ bfsLayer A c r, ∑ v : Fin n, (if f v < f u then edgeTerm u v else 0) ≤
            ∑ u ∈ bfsLayer A c r,
              ∑ v ∈ (bfsBall A c r)ᶜ, A u v * (radWeight q r) ^ 2 := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hfu : f u = radWeight q r := nilliVec_eq_of_mem_layer hkr hu
          have hpt : ∀ v : Fin n, (if f v < f u then edgeTerm u v else 0) ≤
              if v ∈ (bfsBall A c r)ᶜ then A u v * (radWeight q r) ^ 2 else 0 := by
            intro v
            by_cases hlt : f v < f u
            · rw [if_pos hlt]
              have hnot_ball : v ∉ bfsBall A c r := by
                intro hvb
                obtain ⟨j, hjr, hj⟩ := exists_unique_bfsLayer_of_mem_ball hvb
                have hfv : f v = radWeight q j := nilliVec_eq_of_mem_layer hjr hj
                have : radWeight q r ≤ radWeight q j := hrad_anti j r (by omega)
                linarith
              have hfv : f v = 0 := nilliVec_eq_zero_of_not_mem_ball hnot_ball
              have hmemc : v ∈ (bfsBall A c r)ᶜ := Finset.mem_compl.mpr hnot_ball
              simp [hmemc, edgeTerm, hfu, hfv]
            · rw [if_neg hlt]
              split_ifs
              · rcases hG.2.2.1 u v with h0 | h1
                · simp [h0]
                · rw [h1, one_mul]; exact sq_nonneg _
              · exact le_refl 0
          calc ∑ v : Fin n, (if f v < f u then edgeTerm u v else 0)
              ≤ ∑ v : Fin n, if v ∈ (bfsBall A c r)ᶜ then A u v * (radWeight q r) ^ 2 else 0 :=
                Finset.sum_le_sum fun v _ => hpt v
            _ = ∑ v ∈ (bfsBall A c r)ᶜ, A u v * (radWeight q r) ^ 2 := by
                rw [Finset.sum_ite_mem, Finset.univ_inter]
        calc ∑ u ∈ bfsLayer A c r, ∑ v : Fin n, (if f v < f u then edgeTerm u v else 0)
            ≤ ∑ u ∈ bfsLayer A c r,
                (∑ v ∈ (bfsBall A c r)ᶜ, A u v) * (radWeight q r) ^ 2 := by
              refine le_trans hsum_le (le_of_eq (Finset.sum_congr rfl fun u _ => ?_))
              rw [Finset.sum_mul]
          _ ≤ ∑ _u ∈ bfsLayer A c r, q ^ 2 * (radWeight q r) ^ 2 := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hdisj : Disjoint (bfsBall A c r)ᶜ (bfsLayer A c (r - 1)) := by
                rw [Finset.disjoint_left]
                intro v hvc hvprev
                exact (Finset.mem_compl.mp hvc) (mem_bfsBall_iff.mpr
                  (distLe_mono (by omega) (mem_bfsLayer_iff.mp hvprev).1))
              have hd_bd := h_out_deg r hr (le_refl r) u hu (bfsBall A c r)ᶜ hdisj
              rw [← hq_sq] at hd_bd
              exact mul_le_mul_of_nonneg_right hd_bd (sq_nonneg _)
          _ = q ^ 2 * a r := by
              simp only [Finset.sum_const, nsmul_eq_mul, a]; ring
  -- Combine all layer bounds
  calc ∑ k ∈ Finset.range (r + 1), ∑ u ∈ bfsLayer A c k,
          ∑ v : Fin n, (if f v < f u then edgeTerm u v else 0)
      ≤ ∑ k ∈ Finset.range (r + 1),
          (if k = 0 then 0 else if k < r then (q - 1) ^ 2 * a k else q ^ 2 * a r) :=
        Finset.sum_le_sum hlayer_bound
    _ ≤ ∑ k ∈ Finset.range (r + 1),
          ((q - 1) ^ 2 * a k + if k = r then (2 * q - 1) * a r else 0) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkr : k < r + 1 := Finset.mem_range.mp hk
        have ha_nn : 0 ≤ a k := by dsimp [a]; positivity
        by_cases hk0 : k = 0
        · subst hk0; simp [show (0 : ℕ) ≠ r by omega]; positivity
        · by_cases hkl : k < r
          · simp [hk0, hkl, ne_of_lt hkl]
          · have hkeq : k = r := by omega
            subst k; simp [hk0]; nlinarith
    _ = (q - 1) ^ 2 * normSq f + (2 * q - 1) * a r := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hnorm, Finset.sum_ite_eq']
        simp
    _ ≤ (q - 1) ^ 2 * normSq f + ((2 * q - 1) / (r : ℝ)) * normSq f := by
        have h2q : 0 ≤ 2 * q - 1 := by linarith
        have har_le : a r ≤ normSq f / (r : ℝ) := (le_div_iff₀' hr_pos).mpr h_r_ar
        have hmul : (2 * q - 1) * a r ≤ (2 * q - 1) * (normSq f / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left har_le h2q
        linarith [show (2 * q - 1) * (normSq f / (r : ℝ)) =
            ((2 * q - 1) / (r : ℝ)) * normSq f by ring]
    _ = ((d : ℝ) - 2 * q + (2 * q - 1) / (r : ℝ)) * normSq f := by
        have : (q - 1) ^ 2 = (d : ℝ) - 2 * q := by nlinarith [hq_sq]
        rw [this]; ring

/-! ### 2. Main Theorem 1: Expander Mixing, Hoffman Ratio & Alon–Boppana -/

/-- **Theorem 1 (`expander_mixing_and_alon_boppana`)**:
1. **Two-sided Expander Mixing Lemma** (exact spectral parameter `λ = max(λ₂, |λ_min|)` on `𝟏⊥`):
   `|e(S, T) - (d / n) |S| |T|| ≤ λ √(|S| |T| (1 - |S|/n)(1 - |T|/n))`.
2. **One-sided Expander Mixing Lemma** (uses only `λ₂` on `𝟏⊥`):
   `e(S, S) - (d / n) |S|² ≤ λ₂ |S| (1 - |S|/n)`.
3. **Hoffman Independent-Set Ratio Bound**:
   for any independent set `S`, `|S| ≤ n (-λ_min) / (d - λ_min)` (with automatic trace bound
   `λ_min ≤ -d / (n - 1) < 0` when loopless and `n ≥ 2, d > 0`).
4. **Finite-Diameter Alon–Boppana Lower Bound (Nilli 1991)**:
   for any simple `d`-regular graph (`d ≥ 2`) with `dist(u₀, v₀) ≥ 2r + 2` (`r ≥ 1`),
   there exists a nonzero vector `g ⊥ 𝟏` with `⟪g, A g⟫ ≥ (2√(d-1) - (2√(d-1)-1)/r) ‖g‖²`,
   forcing `λ₂ ≥ 2√(d-1) - (2√(d-1)-1)/r`! -/
theorem expander_mixing_and_alon_boppana :
    (∀ {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (d lam : ℝ),
      IsRegularAdj A d → 0 ≤ lam →
      (∀ z : Fin n → ℝ, ∑ u, z u = 0 → |quadBilin A z z| ≤ lam * normSq z) →
      ∀ S T : Finset (Fin n),
        |edgeWeight A S T - (d / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ)| ≤
          lam * Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
            (1 - (S.card : ℝ) / (n : ℝ)) * (1 - (T.card : ℝ) / (n : ℝ)))) ∧
    (∀ {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (d lam2 : ℝ),
      IsRegularAdj A d →
      (∀ z : Fin n → ℝ, ∑ u, z u = 0 → quadBilin A z z ≤ lam2 * normSq z) →
      ∀ S : Finset (Fin n),
        edgeWeight A S S - (d / (n : ℝ)) * (S.card : ℝ) ^ 2 ≤
          lam2 * (S.card : ℝ) * (1 - (S.card : ℝ) / (n : ℝ))) ∧
    (∀ {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (d lamMin : ℝ),
      IsRegularAdj A d → 0 < d → lamMin ≤ 0 →
      (∀ z : Fin n → ℝ, ∑ u, z u = 0 → lamMin * normSq z ≤ quadBilin A z z) →
      (2 ≤ n → (∀ u, A u u = 0) → lamMin ≤ -d / ((n : ℝ) - 1)) ∧
      ∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, A u v = 0) →
        (S.card : ℝ) ≤ (n : ℝ) * (-lamMin) / (d - lamMin)) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d r : ℕ),
      IsSimpleRegular A d → 2 ≤ d → 1 ≤ r →
      ∀ u₀ v₀ : Fin n, ¬ distLe A (2 * r + 1) u₀ v₀ →
        ∃ g : Fin n → ℝ, ∑ u, g u = 0 ∧ 0 < normSq g ∧
          (2 * Real.sqrt ((d : ℝ) - 1) - (2 * Real.sqrt ((d : ℝ) - 1) - 1) / (r : ℝ)) *
            normSq g ≤ quadBilin A g g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- 1. Two-sided Expander Mixing Lemma (with sharp 4th-root polarization!)
  · intro n hn A d lam hreg hlam hspec S T
    have hq := quadBilin_centeredInd hn hreg S T
    have hnx := normSq_centeredInd hn S
    have hny := normSq_centeredInd hn T
    have hsq_eq : normSq (centeredInd S) * normSq (centeredInd T) =
        (S.card : ℝ) * (T.card : ℝ) *
          (1 - (S.card : ℝ) / (n : ℝ)) * (1 - (T.card : ℝ) / (n : ℝ)) := by
      rw [hnx, hny]; ring
    rw [← hq, ← hsq_eq]
    set x := centeredInd S
    set y := centeredInd T
    have hx : ∑ u, x u = 0 := sum_centeredInd hn S
    have hy : ∑ u, y u = 0 := sum_centeredInd hn T
    have hnx_nn : 0 ≤ normSq x := Finset.sum_nonneg fun u _ => sq_nonneg _
    have hny_nn : 0 ≤ normSq y := Finset.sum_nonneg fun u _ => sq_nonneg _
    by_cases hxz : normSq x = 0
    · have hxe : ∀ u, x u = 0 := fun u => sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun w _ => sq_nonneg (x w)).mp hxz u (Finset.mem_univ u))
      simp [quadBilin, hxe, hxz]
    by_cases hyz : normSq y = 0
    · have hye : ∀ v, y v = 0 := fun v => sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun w _ => sq_nonneg (y w)).mp hyz v (Finset.mem_univ v))
      simp [quadBilin, hye, hyz]
    have hnx_pos : 0 < normSq x := lt_of_le_of_ne hnx_nn (Ne.symm hxz)
    have hny_pos : 0 < normSq y := lt_of_le_of_ne hny_nn (Ne.symm hyz)
    set s : ℝ := Real.sqrt (normSq y / normSq x)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hny_pos hnx_pos)
    have hs_sq : s ^ 2 = normSq y / normSq x := Real.sq_sqrt (div_nonneg hny_nn hnx_nn)
    set t : ℝ := Real.sqrt s
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hs_pos
    have ht_sq : t ^ 2 = s := Real.sq_sqrt (le_of_lt hs_pos)
    have htinv_sq : t⁻¹ ^ 2 = s⁻¹ := by rw [inv_pow, ht_sq]
    let p : Fin n → ℝ := fun u => t * x u + t⁻¹ * y u
    let q : Fin n → ℝ := fun u => t * x u - t⁻¹ * y u
    have hp_orth : ∑ u, p u = 0 := by
      simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, mul_zero, add_zero]
    have hq_orth : ∑ u, q u = 0 := by
      simp only [q, Finset.sum_sub_distrib, ← Finset.mul_sum, hx, hy, mul_zero, sub_zero]
    have hpol : quadBilin A p p - quadBilin A q q = 4 * quadBilin A x y := by
      have hpa : quadBilin A p p = t ^ 2 * quadBilin A x x + 2 * quadBilin A x y +
          t⁻¹ ^ 2 * quadBilin A y y := by
        change quadBilin A (fun u => t * x u + t⁻¹ * y u) (fun u => t * x u + t⁻¹ * y u) = _
        rw [quadBilin_add_left, quadBilin_add_right, quadBilin_add_right,
          quadBilin_smul_left, quadBilin_smul_right, quadBilin_smul_left, quadBilin_smul_right,
          quadBilin_smul_left, quadBilin_smul_right, quadBilin_smul_left, quadBilin_smul_right,
          quadBilin_symm hreg.1 y x]
        have h1 : t * t⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt ht_pos)
        ring_nf; rw [h1]; ring
      have hqa : quadBilin A q q = t ^ 2 * quadBilin A x x - 2 * quadBilin A x y +
          t⁻¹ ^ 2 * quadBilin A y y := by
        change quadBilin A (fun u => t * x u - t⁻¹ * y u) (fun u => t * x u - t⁻¹ * y u) = _
        rw [quadBilin_sub_left, quadBilin_sub_right, quadBilin_sub_right,
          quadBilin_smul_left, quadBilin_smul_right, quadBilin_smul_left, quadBilin_smul_right,
          quadBilin_smul_left, quadBilin_smul_right, quadBilin_smul_left, quadBilin_smul_right,
          quadBilin_symm hreg.1 y x]
        have h1 : t * t⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt ht_pos)
        ring_nf; rw [h1]; ring
      linarith
    have hpara : normSq p + normSq q = 2 * (s * normSq x + s⁻¹ * normSq y) := by
      unfold normSq
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ u, (p u) ^ 2 + (q u) ^ 2 = 2 * (t ^ 2 * (x u) ^ 2 + t⁻¹ ^ 2 * (y u) ^ 2) := by
        intro u; dsimp [p, q]; ring
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ht_sq, htinv_sq]
    have hterm1 : s * normSq x = Real.sqrt (normSq x * normSq y) := by
      have : (s * normSq x) ^ 2 = normSq x * normSq y := by
        rw [mul_pow, hs_sq]; field_simp [ne_of_gt hnx_pos]
      rw [← this, Real.sqrt_sq (mul_nonneg (le_of_lt hs_pos) hnx_nn)]
    have hterm2 : s⁻¹ * normSq y = Real.sqrt (normSq x * normSq y) := by
      have : (s⁻¹ * normSq y) ^ 2 = normSq x * normSq y := by
        rw [mul_pow, inv_pow, hs_sq, inv_div]; field_simp [ne_of_gt hny_pos]
      rw [← this, Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr (le_of_lt hs_pos)) hny_nn)]
    have hRHS : normSq p + normSq q = 4 * Real.sqrt (normSq x * normSq y) := by
      rw [hpara, hterm1, hterm2]; ring
    have hb1 := hspec p hp_orth
    have hb2 := hspec q hq_orth
    have h4 : 4 * |quadBilin A x y| ≤ lam * (normSq p + normSq q) := by
      have : |4 * quadBilin A x y| ≤ |quadBilin A p p| + |quadBilin A q q| := by
        rw [← hpol]; exact abs_sub _ _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this
      linarith
    rw [hRHS] at h4
    linarith
  -- 2. One-sided EML (uses only `λ₂`)
  · intro n hn A d lam2 hreg hspec S
    have hq := quadBilin_centeredInd hn hreg S S
    have hnx := normSq_centeredInd hn S
    have hb := hspec (centeredInd S) (sum_centeredInd hn S)
    rw [hq, hnx] at hb
    linarith
  -- 3. Hoffman independent-set ratio bound + automatic trace bound
  · intro n hn A d lamMin hreg hd hle0 hspec
    refine ⟨?_, ?_⟩
    · intro hn2 hdiag
      have hsum_q : ∑ u : Fin n, quadBilin A (centeredInd {u}) (centeredInd {u}) = -d := by
        have hpt : ∀ u : Fin n, quadBilin A (centeredInd {u}) (centeredInd {u}) =
            -d / (n : ℝ) := by
          intro u
          rw [quadBilin_centeredInd hn hreg {u} {u}]
          simp [edgeWeight, hdiag u]; ring
        simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn']
      have hsum_n : ∑ u : Fin n, normSq (centeredInd {u}) = (n : ℝ) - 1 := by
        have hpt : ∀ u : Fin n, normSq (centeredInd {u}) = 1 - 1 / (n : ℝ) := by
          intro u; rw [normSq_centeredInd hn {u}]; simp
        simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn']
      have hsum_le : lamMin * ∑ u : Fin n, normSq (centeredInd {u}) ≤
          ∑ u : Fin n, quadBilin A (centeredInd {u}) (centeredInd {u}) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun u _ => hspec (centeredInd {u}) (sum_centeredInd hn {u})
      rw [hsum_n, hsum_q] at hsum_le
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      exact (le_div_iff₀ hn1_pos).mpr hsum_le
    · intro S hInd
      have he0 : edgeWeight A S S = 0 :=
        Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => hInd u hu v hv
      have hq := quadBilin_centeredInd hn hreg S S
      rw [he0] at hq
      have hnx := normSq_centeredInd hn S
      have hb := hspec (centeredInd S) (sum_centeredInd hn S)
      rw [hq, hnx] at hb
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hdl_pos : 0 < d - lamMin := by linarith
      by_cases hS0 : S.card = 0
      · simp only [hS0, Nat.cast_zero]
        exact div_nonneg (mul_nonneg (le_of_lt hn_pos) (by linarith)) (le_of_lt hdl_pos)
      · have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
        have hstep : lamMin * (1 - (S.card : ℝ) / (n : ℝ)) ≤ -(d / (n : ℝ)) * (S.card : ℝ) := by
          nlinarith
        have hstep2 : (d - lamMin) * (S.card : ℝ) ≤ (n : ℝ) * (-lamMin) := by
          have := mul_le_mul_of_nonneg_left hstep (le_of_lt hn_pos)
          field_simp [ne_of_gt hn_pos] at this
          linarith
        exact (le_div_iff₀' hdl_pos).mpr hstep2
  -- 4. Finite-diameter Alon–Boppana (Nilli 1991)
  · intro n A d r hG hd hr u₀ v₀ hdist
    set q := Real.sqrt ((d : ℝ) - 1)
    have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
    let f₁ := nilliVec A u₀ r q
    let f₂ := nilliVec A v₀ r q
    have hf₁_nn : ∀ u, 0 ≤ f₁ u := fun u => nilliVec_nonneg hq_nn
    have hf₂_nn : ∀ u, 0 ≤ f₂ u := fun u => nilliVec_nonneg hq_nn
    have hf₁_pos : 0 < ∑ u : Fin n, f₁ u := by
      have : (1 : ℝ) ≤ ∑ u : Fin n, f₁ u := by
        calc (1 : ℝ) = f₁ u₀ := (nilliVec_center (A := A) (c := u₀) (r := r) (q := q)).symm
          _ ≤ ∑ u : Fin n, f₁ u := Finset.single_le_sum (fun u _ => hf₁_nn u) (Finset.mem_univ u₀)
      linarith
    have hf₂_pos : 0 < ∑ u : Fin n, f₂ u := by
      have : (1 : ℝ) ≤ ∑ u : Fin n, f₂ u := by
        calc (1 : ℝ) = f₂ v₀ := (nilliVec_center (A := A) (c := v₀) (r := r) (q := q)).symm
          _ ≤ ∑ u : Fin n, f₂ u := Finset.single_le_sum (fun u _ => hf₂_nn u) (Finset.mem_univ v₀)
      linarith
    set c : ℝ := (∑ u : Fin n, f₁ u) / (∑ u : Fin n, f₂ u)
    let g : Fin n → ℝ := fun u => f₁ u - c * f₂ u
    refine ⟨g, ?_, ?_, ?_⟩
    · simp only [g, Finset.sum_sub_distrib, ← Finset.mul_sum, c]
      rw [div_mul_cancel₀ _ (ne_of_gt hf₂_pos), sub_self]
    · have hdisj : ∀ u, f₁ u * f₂ u = 0 := by
        intro u
        by_cases hu1 : u ∈ bfsBall A u₀ r
        · have hu2 : u ∉ bfsBall A v₀ r := by
            intro h2
            exact hdist (distLe_mono (by omega)
              (distLe_trans (mem_bfsBall_iff.mp hu1) (distLe_symm hG.1 (mem_bfsBall_iff.mp h2))))
          simp [f₂, nilliVec_eq_zero_of_not_mem_ball hu2]
        · simp [f₁, nilliVec_eq_zero_of_not_mem_ball hu1]
      have hnorm_g : normSq g = normSq f₁ + c ^ 2 * normSq f₂ := by
        unfold normSq
        have hpt : ∀ u, (g u) ^ 2 = (f₁ u) ^ 2 + c ^ 2 * (f₂ u) ^ 2 := by
          intro u
          change (f₁ u - c * f₂ u) ^ 2 = _
          rw [show (f₁ u - c * f₂ u) ^ 2 =
            (f₁ u) ^ 2 + c ^ 2 * (f₂ u) ^ 2 - 2 * c * (f₁ u * f₂ u) by ring, hdisj u]
          ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hnorm_g]
      have h1 : (1 : ℝ) ≤ normSq f₁ := by
        calc (1 : ℝ) = (f₁ u₀) ^ 2 := by simp [f₁, nilliVec_center]
          _ ≤ normSq f₁ := Finset.single_le_sum (fun u _ => sq_nonneg (f₁ u)) (Finset.mem_univ u₀)
      have h2 : 0 ≤ c ^ 2 * normSq f₂ := by
        exact mul_nonneg (sq_nonneg c) (Finset.sum_nonneg fun u _ => sq_nonneg _)
      linarith
    · have hdisj : ∀ u, f₁ u * f₂ u = 0 := by
        intro u
        by_cases hu1 : u ∈ bfsBall A u₀ r
        · have hu2 : u ∉ bfsBall A v₀ r := by
            intro h2
            exact hdist (distLe_mono (by omega)
              (distLe_trans (mem_bfsBall_iff.mp hu1) (distLe_symm hG.1 (mem_bfsBall_iff.mp h2))))
          simp [f₂, nilliVec_eq_zero_of_not_mem_ball hu2]
        · simp [f₁, nilliVec_eq_zero_of_not_mem_ball hu1]
      have hno_cross : ∀ u v, f₁ u * A u v * f₂ v = 0 := by
        intro u v
        by_cases hu1 : u ∈ bfsBall A u₀ r
        · by_cases hv2 : v ∈ bfsBall A v₀ r
          · have hA0 : A u v = 0 := by
              rcases hG.2.2.1 u v with h0 | h1
              · exact h0
              · exfalso
                have hstep : distLe A (r + 1) u₀ v := distLe_step (mem_bfsBall_iff.mp hu1) h1
                have htot : distLe A ((r + 1) + r) u₀ v₀ :=
                  distLe_trans hstep (distLe_symm hG.1 (mem_bfsBall_iff.mp hv2))
                exact hdist (by convert htot using 1; omega)
            simp [hA0]
          · simp [f₂, nilliVec_eq_zero_of_not_mem_ball hv2]
        · simp [f₁, nilliVec_eq_zero_of_not_mem_ball hu1]
      have hcross_zero : quadBilin A f₁ f₂ = 0 := by
        unfold quadBilin
        exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => hno_cross u v
      have hquad_g : quadBilin A g g = quadBilin A f₁ f₁ + c ^ 2 * quadBilin A f₂ f₂ := by
        change quadBilin A (fun u => f₁ u - c * f₂ u) (fun u => f₁ u - c * f₂ u) = _
        rw [quadBilin_sub_left, quadBilin_sub_right, quadBilin_sub_right,
          quadBilin_smul_left, quadBilin_smul_right, quadBilin_smul_left, quadBilin_smul_right,
          quadBilin_symm hG.1 f₂ f₁, hcross_zero]
        ring
      have hnorm_g : normSq g = normSq f₁ + c ^ 2 * normSq f₂ := by
        unfold normSq
        have hpt : ∀ u, (g u) ^ 2 = (f₁ u) ^ 2 + c ^ 2 * (f₂ u) ^ 2 := by
          intro u
          change (f₁ u - c * f₂ u) ^ 2 = _
          rw [show (f₁ u - c * f₂ u) ^ 2 =
            (f₁ u) ^ 2 + c ^ 2 * (f₂ u) ^ 2 - 2 * c * (f₁ u * f₂ u) by ring, hdisj u]
          ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hb1 := nilli_ball_dirichlet_le hG hd hr u₀
      have hb2 := nilli_ball_dirichlet_le hG hd hr v₀
      dsimp only at hb1 hb2
      rw [hquad_g, hnorm_g]
      nlinarith [sq_nonneg c]

/-! ### 3. Spectral Laplacian Pseudoinverse, Connected Components & Foster's Theorem -/

lemma graphLap_isHermitian {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsWeightedGraph W) :
    (graphLap W).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, star_trivial, graphLap, Matrix.sub_apply,
    Matrix.diagonal_apply]
  rw [hW.1 v u]
  by_cases h : u = v <;> simp [h, eq_comm]

lemma graphLap_symm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsWeightedGraph W) :
    ∀ u v, graphLap W u v = graphLap W v u := by
  intro u v
  simp only [graphLap, Matrix.sub_apply, Matrix.diagonal_apply]
  rw [hW.1 u v]
  by_cases h : u = v <;> simp [h, eq_comm]

lemma graphLap_quad_eq_dirichlet {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsWeightedGraph W)
    (x : Fin n → ℝ) :
    dotProduct x (graphLap W *ᵥ x) =
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, W u v * (x u - x v) ^ 2 := by
  rw [← quadBilin_eq_dotProduct_mulVec]
  unfold quadBilin graphLap
  have hexp : ∀ u v : Fin n,
      W u v * (x u - x v) ^ 2 =
        W u v * (x u) ^ 2 - 2 * (x u * W u v * x v) + W u v * (x v) ^ 2 := fun u v => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hs : ∑ u : Fin n, ∑ v : Fin n, W u v * (x v) ^ 2 =
      ∑ u : Fin n, ∑ v : Fin n, W u v * (x u) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [hW.1 u v]
  rw [hs]
  have hlhs : ∑ u : Fin n, ∑ v : Fin n,
      x u * (Matrix.diagonal (fun w => ∑ t : Fin n, W w t) - W) u v * x v =
      (∑ u : Fin n, ∑ v : Fin n, W u v * (x u) ^ 2) -
        ∑ u : Fin n, ∑ v : Fin n, x u * W u v * x v := by
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    · intro v _ hvu; simp [Ne.symm hvu]
    · intro h; exact absurd (Finset.mem_univ u) h
  rw [hlhs]; ring

lemma graphLap_psd {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsWeightedGraph W)
    (x : Fin n → ℝ) :
    0 ≤ dotProduct x (graphLap W *ᵥ x) := by
  rw [graphLap_quad_eq_dirichlet hW]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun v _ => mul_nonneg (hW.2.2 u v) (sq_nonneg _))

lemma graphLap_mulVec_entry {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (u : Fin n) :
    (graphLap W *ᵥ x) u = ∑ v : Fin n, W u v * (x u - x v) := by
  unfold graphLap Matrix.mulVec dotProduct
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, sub_mul, Finset.sum_sub_distrib]
  have hd : ∑ v : Fin n, (if u = v then ∑ t : Fin n, W u t else 0) * x v =
      (∑ v : Fin n, W u v) * x u := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; simp [Ne.symm hvu]
    · intro h; exact absurd (Finset.mem_univ u) h
  rw [hd, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- Edge connectivity relation: vertices connected by a path of strictly positive weights. -/
def sameComp {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => 0 < W a b) u v

lemma sameComp_refl {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (u : Fin n) : sameComp W u u :=
  Relation.ReflTransGen.refl

lemma sameComp_symm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsWeightedGraph W)
    {u v : Fin n} (h : sameComp W u v) : sameComp W v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (by rwa [hW.1]) ih

lemma sameComp_trans {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {u v w : Fin n}
    (h1 : sameComp W u v) (h2 : sameComp W v w) : sameComp W u w :=
  Relation.ReflTransGen.trans h1 h2

/-- Connected component of vertex `u` as a `Finset (Fin n)`. -/
noncomputable def compSet {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (u : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => sameComp W u v)

lemma mem_compSet_iff {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {u v : Fin n} :
    v ∈ compSet W u ↔ sameComp W u v := by
  classical
  simp [compSet]

lemma compSet_eq_of_sameComp {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsWeightedGraph W)
    {u v : Fin n} (h : sameComp W u v) : compSet W u = compSet W v := by
  ext w
  simp only [mem_compSet_iff]
  exact ⟨fun huw => sameComp_trans (sameComp_symm hW h) huw,
    fun hvw => sameComp_trans h hvw⟩

lemma compSet_card_pos {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (u : Fin n) :
    0 < (compSet W u).card :=
  Finset.card_pos.mpr ⟨u, mem_compSet_iff.mpr (sameComp_refl W u)⟩

/-- Number of connected components of `W`. -/
noncomputable def numComps {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℕ := by
  classical
  exact (Finset.univ.image (compSet W)).card

lemma graphLap_mulVec_eq_zero_iff {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsWeightedGraph W)
    (x : Fin n → ℝ) :
    graphLap W *ᵥ x = 0 ↔ ∀ u v, sameComp W u v → x u = x v := by
  constructor
  · intro hx u v huv
    have hq : dotProduct x (graphLap W *ᵥ x) = 0 := by simp [hx]
    rw [graphLap_quad_eq_dirichlet hW] at hq
    have hsum0 : ∑ a : Fin n, ∑ b : Fin n, W a b * (x a - x b) ^ 2 = 0 := by linarith
    have hedge : ∀ a b, 0 < W a b → x a = x b := by
      intro a b hab
      have ha0 : ∑ b' : Fin n, W a b' * (x a - x b') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a' _ =>
          Finset.sum_nonneg fun b' _ => mul_nonneg (hW.2.2 a' b') (sq_nonneg _)).mp
          hsum0 a (Finset.mem_univ a)
      have hab0 : W a b * (x a - x b) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b' _ =>
          mul_nonneg (hW.2.2 a b') (sq_nonneg _)).mp ha0 b (Finset.mem_univ b)
      have hsq0 : (x a - x b) ^ 2 = 0 := (mul_eq_zero.mp hab0).resolve_left (ne_of_gt hab)
      linarith [sq_eq_zero_iff.mp hsq0]
    induction huv with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (hedge _ _ hstep)
  · intro hconst
    ext u
    rw [graphLap_mulVec_entry]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hpos : 0 < W u v
    · have : x u = x v := hconst u v (Relation.ReflTransGen.single hpos)
      simp [this]
    · have h0 : W u v = 0 := le_antisymm (not_lt.mp hpos) (hW.2.2 u v)
      simp [h0]

lemma sum_compSet_graphLap_mulVec {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsWeightedGraph W)
    (y : Fin n → ℝ) (u : Fin n) :
    ∑ a ∈ compSet W u, (graphLap W *ᵥ y) a = 0 := by
  simp_rw [graphLap_mulVec_entry]
  have hzero_out : ∀ a ∈ compSet W u,
      ∑ b : Fin n, W a b * (y a - y b) = ∑ b ∈ compSet W u, W a b * (y a - y b) := by
    intro a ha
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
    have h0 : W a b = 0 := by
      by_contra hne
      have hpos : 0 < W a b := lt_of_le_of_ne (hW.2.2 a b) (Ne.symm hne)
      exact hb (mem_compSet_iff.mpr
        (sameComp_trans (mem_compSet_iff.mp ha) (Relation.ReflTransGen.single hpos)))
    simp [h0]
  rw [Finset.sum_congr rfl hzero_out]
  have hswap : ∑ a ∈ compSet W u, ∑ b ∈ compSet W u, W a b * (y a - y b) =
      -(∑ a ∈ compSet W u, ∑ b ∈ compSet W u, W a b * (y a - y b)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => by rw [hW.1 a b]; ring
  linarith

/-- Spectral Moore–Penrose pseudoinverse `L⁺` of a symmetric matrix `L`. -/
noncomputable def spectralPinverse {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) : Matrix (Fin n) (Fin n) ℝ :=
  let U : Matrix (Fin n) (Fin n) ℝ := hL.eigenvectorUnitary.val
  let lam := hL.eigenvalues
  U * Matrix.diagonal (fun i => if lam i = 0 then 0 else (lam i)⁻¹) * Uᵀ

/-- Spectral orthogonal projection `P₀` onto `ker(L)`. -/
noncomputable def spectralKerProj {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) : Matrix (Fin n) (Fin n) ℝ :=
  let U : Matrix (Fin n) (Fin n) ℝ := hL.eigenvectorUnitary.val
  let lam := hL.eigenvalues
  U * Matrix.diagonal (fun i => if lam i = 0 then 1 else 0) * Uᵀ

/-- Effective resistance `R_eff(u, v) = (e_u - e_v)ᵀ L⁺ (e_u - e_v)`. -/
noncomputable def effRes {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsWeightedGraph W)
    (u v : Fin n) : ℝ :=
  let Lpinv := spectralPinverse (graphLap_isHermitian hW)
  let d := fun x => stdBasis u x - stdBasis v x
  dotProduct d (Lpinv *ᵥ d)

/-- Basic spectral Moore–Penrose identities for any real symmetric matrix `L`. -/
lemma spectralPinverse_props {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian) :
    let Lp := spectralPinverse hL
    let P0 := spectralKerProj hL
    Lpᵀ = Lp ∧
    P0ᵀ = P0 ∧
    L * Lp = Lp * L ∧
    L * Lp + P0 = 1 ∧
    L * Lp * L = L ∧
    Lp * L * Lp = Lp ∧
    L * P0 = 0 ∧
    Matrix.trace (L * Lp) + Matrix.trace P0 = (n : ℝ) := by
  set U : Matrix (Fin n) (Fin n) ℝ := hL.eigenvectorUnitary.val
  set lam : Fin n → ℝ := hL.eigenvalues
  have hU1 : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.mem_unitaryGroup_iff'.mp hL.eigenvectorUnitary.prop
  have hU2 : U * Uᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.mem_unitaryGroup_iff.mp hL.eigenvectorUnitary.prop
  have hspec : L = U * Matrix.diagonal lam * Uᵀ := by
    have hs := hL.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    change L = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ at hs
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hs
  have hmul_diag : ∀ f g : Fin n → ℝ,
      (U * Matrix.diagonal f * Uᵀ) * (U * Matrix.diagonal g * Uᵀ) =
        U * Matrix.diagonal (fun i => f i * g i) * Uᵀ := by
    intro f g
    have hassoc : (U * Matrix.diagonal f * Uᵀ) * (U * Matrix.diagonal g * Uᵀ) =
        U * (Matrix.diagonal f * (Uᵀ * U) * Matrix.diagonal g) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hU1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  have hdiag_t : ∀ f : Fin n → ℝ,
      (U * Matrix.diagonal f * Uᵀ)ᵀ = U * Matrix.diagonal f * Uᵀ := by
    intro f
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  set Lp := spectralPinverse hL
  set P0 := spectralKerProj hL
  have hLp_def : Lp = U * Matrix.diagonal (fun i => if lam i = 0 then 0 else (lam i)⁻¹) * Uᵀ := rfl
  have hP0_def : P0 = U * Matrix.diagonal (fun i => if lam i = 0 then 1 else 0) * Uᵀ := rfl
  have hLLp : L * Lp = U * Matrix.diagonal (fun i => if lam i = 0 then 0 else 1) * Uᵀ := by
    rw [hspec, hLp_def, hmul_diag]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; by_cases h0 : lam i = 0 <;> simp [h0]
    · simp [hij]
  have hLpL : Lp * L = U * Matrix.diagonal (fun i => if lam i = 0 then 0 else 1) * Uᵀ := by
    rw [hspec, hLp_def, hmul_diag]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; by_cases h0 : lam i = 0 <;> simp [h0]
    · simp [hij]
  have hsum : L * Lp + P0 = 1 := by
    rw [hLLp, hP0_def, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    have h1 : (fun i => (if lam i = 0 then (0 : ℝ) else 1) +
        (if lam i = 0 then 1 else 0)) = fun _ => 1 := by
      ext i; by_cases h0 : lam i = 0 <;> simp [h0]
    rw [h1, Matrix.diagonal_one, Matrix.mul_one, hU2]
  refine ⟨by rw [hLp_def]; exact hdiag_t _,
    by rw [hP0_def]; exact hdiag_t _,
    by rw [hLLp, hLpL],
    hsum, ?_, ?_, ?_, ?_⟩
  · rw [hLLp, hspec, hmul_diag]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; by_cases h0 : lam i = 0 <;> simp [h0]
    · simp [hij]
  · rw [hLpL, hLp_def, hmul_diag]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; by_cases h0 : lam i = 0 <;> simp [h0]
    · simp [hij]
  · rw [hspec, hP0_def, hmul_diag]
    have hz : (fun i => lam i * if lam i = 0 then (1 : ℝ) else 0) = fun _ => 0 := by
      ext i; by_cases h0 : lam i = 0 <;> simp [h0]
    rw [hz, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
  · rw [← Matrix.trace_add, hsum, Matrix.trace_one, Fintype.card_fin]

/-- Uniqueness of the symmetric commuting Moore–Penrose pseudoinverse. -/
lemma spectralPinverse_unique {n : ℕ} {L M : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian)
    (hMsym : Mᵀ = M) (hcomm : L * M = M * L) (h1 : L * M * L = L) (h2 : M * L * M = M) :
    M = spectralPinverse hL := by
  obtain ⟨hLpsym, _, hLpcomm, _, hLp1, hLp2, _, _⟩ := spectralPinverse_props hL
  set Lp := spectralPinverse hL
  have hLs : Lᵀ = L := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hL
  have hLM_eq : L * M = L * Lp := by
    have ht : (L * M)ᵀ = L * M := by rw [Matrix.transpose_mul, hMsym, hLs, hcomm]
    have ht2 : (L * Lp)ᵀ = L * Lp := by rw [Matrix.transpose_mul, hLpsym, hLs, hLpcomm]
    calc L * M = (L * Lp * L) * M := by rw [hLp1]
      _ = L * Lp * (L * M) := by simp only [Matrix.mul_assoc]
      _ = (L * Lp)ᵀ * (L * M)ᵀ := by rw [ht2, ht]
      _ = ((L * M) * (L * Lp))ᵀ := by rw [Matrix.transpose_mul (L * M) (L * Lp)]
      _ = (L * M * L * Lp)ᵀ := by simp only [Matrix.mul_assoc]
      _ = (L * Lp)ᵀ := by rw [h1]
      _ = L * Lp := ht2
  calc M = M * L * M := h2.symm
    _ = (L * M) * M := by rw [hcomm]
    _ = (L * Lp) * M := by rw [hLM_eq]
    _ = Lp * (L * M) := by rw [hLpcomm, Matrix.mul_assoc]
    _ = Lp * (L * Lp) := by rw [hLM_eq]
    _ = Lp := by rw [← Matrix.mul_assoc, hLp2]

lemma spectralPinverse_psd {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsWeightedGraph W)
    (x : Fin n → ℝ) :
    0 ≤ dotProduct x (spectralPinverse (graphLap_isHermitian hW) *ᵥ x) := by
  set hL := graphLap_isHermitian hW
  set U : Matrix (Fin n) (Fin n) ℝ := hL.eigenvectorUnitary.val
  set lam : Fin n → ℝ := hL.eigenvalues
  have hU1 : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.mem_unitaryGroup_iff'.mp hL.eigenvectorUnitary.prop
  have hspec : graphLap W = U * Matrix.diagonal lam * Uᵀ := by
    have hs := hL.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    change graphLap W = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ at hs
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hs
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := by
    intro i
    let ei := stdBasis i
    have hp := graphLap_psd hW (U *ᵥ ei)
    have hval : dotProduct (U *ᵥ ei) (graphLap W *ᵥ (U *ᵥ ei)) = lam i := by
      have hmul : graphLap W *ᵥ (U *ᵥ ei) = U *ᵥ (Matrix.diagonal lam *ᵥ ei) := by
        calc graphLap W *ᵥ (U *ᵥ ei)
            = (U * Matrix.diagonal lam * Uᵀ) *ᵥ (U *ᵥ ei) := by rw [hspec]
          _ = (U * Matrix.diagonal lam * (Uᵀ * U)) *ᵥ ei := by
              rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
          _ = (U * Matrix.diagonal lam) *ᵥ ei := by rw [hU1, Matrix.mul_one]
          _ = U *ᵥ (Matrix.diagonal lam *ᵥ ei) := (Matrix.mulVec_mulVec ei U _).symm
      rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU1,
        Matrix.one_mulVec]
      simp [ei, stdBasis, dotProduct, Matrix.mulVec_diagonal]
    linarith
  have hquad : dotProduct x (spectralPinverse hL *ᵥ x) =
      ∑ i : Fin n, (if lam i = 0 then 0 else (lam i)⁻¹) * ((Uᵀ *ᵥ x) i) ^ 2 := by
    unfold spectralPinverse
    have hmul : (U * Matrix.diagonal (fun i => if lam i = 0 then 0 else (lam i)⁻¹) * Uᵀ) *ᵥ x =
        U *ᵥ (Matrix.diagonal (fun i => if lam i = 0 then 0 else (lam i)⁻¹) *ᵥ (Uᵀ *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hmul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm, mul_comm]
  rw [hquad]
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · simp
  · exact mul_nonneg (inv_nonneg.mpr (hlam_nn i)) (sq_nonneg _)

/-- Exact trace of `P₀` equals the number of connected components `numComps W`. -/
lemma trace_spectralKerProj_eq_numComps {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsWeightedGraph W) :
    Matrix.trace (spectralKerProj (graphLap_isHermitian hW)) = (numComps W : ℝ) := by
  classical
  set hL := graphLap_isHermitian hW
  set L := graphLap W
  set Lp := spectralPinverse hL
  set P0 := spectralKerProj hL
  obtain ⟨_, _, _, hsum, _, _, hLP0, _⟩ := spectralPinverse_props hL
  let Q : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun u w => if sameComp W u w then ((compSet W u).card : ℝ)⁻¹ else 0
  have hQ_mulVec : ∀ x : Fin n → ℝ, ∀ u : Fin n,
      (Q *ᵥ x) u = ((compSet W u).card : ℝ)⁻¹ * ∑ w ∈ compSet W u, x w := by
    intro x u
    simp only [Q, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul, Finset.mul_sum]
    rw [← Finset.sum_filter]
    simp [compSet]
  have hQP0 : Q * P0 = P0 := by
    ext u v
    have hv : (Q *ᵥ (fun a => P0 a v)) u = P0 u v := by
      rw [hQ_mulVec]
      have hker : L *ᵥ (fun a => P0 a v) = 0 := by
        ext a; have := congrFun (congrFun hLP0 a) v
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
      have hconst := (graphLap_mulVec_eq_zero_iff hW _).mp hker
      calc ((compSet W u).card : ℝ)⁻¹ * ∑ w ∈ compSet W u, P0 w v
          = ((compSet W u).card : ℝ)⁻¹ * ∑ _w ∈ compSet W u, P0 u v := by
            congr 1; refine Finset.sum_congr rfl fun w hw => ?_
            exact hconst w u (sameComp_symm hW (mem_compSet_iff.mp hw))
        _ = P0 u v := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt (compSet_card_pos W u))), one_mul]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hv
  have hQLLp : Q * (L * Lp) = 0 := by
    ext u v
    have hv : (Q *ᵥ (L *ᵥ (fun a => Lp a v))) u = 0 := by
      rw [hQ_mulVec, sum_compSet_graphLap_mulVec hW, mul_zero]
    have hmul : (Q * (L * Lp)) u v = (Q *ᵥ (L *ᵥ (fun a => Lp a v))) u := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hmul, hv, Matrix.zero_apply]
  have hQ_eq : Q = P0 := by
    calc Q = Q * 1 := (Matrix.mul_one Q).symm
      _ = Q * (L * Lp + P0) := by rw [hsum]
      _ = Q * (L * Lp) + Q * P0 := Matrix.mul_add Q (L * Lp) P0
      _ = P0 := by rw [hQLLp, hQP0, zero_add]
  rw [← hQ_eq, Matrix.trace]
  simp only [Matrix.diag_apply, Q, Matrix.of_apply, sameComp_refl, ↓reduceIte]
  -- Group `∑ u, (|compSet u|)⁻¹` by distinct components `C ∈ Finset.univ.image (compSet W)`
  have hfib : ∑ u : Fin n, ((compSet W u).card : ℝ)⁻¹ =
      ∑ C ∈ Finset.univ.image (compSet W),
        ∑ u ∈ Finset.univ.filter (fun x => compSet W x = C), (C.card : ℝ)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := compSet W)
      (fun u _ => Finset.mem_image_of_mem _ (Finset.mem_univ u))]
    refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun u hu => ?_
    rw [(Finset.mem_filter.mp hu).2]
  rw [hfib]
  have heq : ∀ C ∈ Finset.univ.image (compSet W),
      ∑ u ∈ Finset.univ.filter (fun x => compSet W x = C), (C.card : ℝ)⁻¹ = 1 := by
    intro C hC
    obtain ⟨u0, _, rfl⟩ := Finset.mem_image.mp hC
    have hset : Finset.univ.filter (fun x => compSet W x = compSet W u0) = compSet W u0 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_compSet_iff]
      constructor
      · intro heq'
        have hx : x ∈ compSet W x := mem_compSet_iff.mpr (sameComp_refl W x)
        rw [heq'] at hx; exact mem_compSet_iff.mp hx
      · intro hsc; exact compSet_eq_of_sameComp hW (sameComp_symm hW hsc)
    rw [hset, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt (compSet_card_pos W u0)))]
  rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

lemma graphLap_pinv_voltage {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsWeightedGraph W)
    {s t : Fin n} (hst : sameComp W s t) :
    let d := fun x => stdBasis s x - stdBasis t x
    let φ := spectralPinverse (graphLap_isHermitian hW) *ᵥ d
    graphLap W *ᵥ φ = d := by
  intro d φ
  set hL := graphLap_isHermitian hW
  obtain ⟨_, _, _, hsum, _, _, hLP0, _⟩ := spectralPinverse_props hL
  have hP0_d : spectralKerProj hL *ᵥ d = 0 := by
    have hL_d : ∀ u, (spectralKerProj hL *ᵥ d) u =
        spectralKerProj hL u s - spectralKerProj hL u t := by
      intro u; simp [d, stdBasis, Matrix.mulVec, dotProduct, mul_sub]
    ext u; rw [hL_d, Pi.zero_apply]
    have hker : graphLap W *ᵥ (fun a => spectralKerProj hL a u) = 0 := by
      ext a; have := congrFun (congrFun hLP0 a) u
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    have hconst := (graphLap_mulVec_eq_zero_iff hW _).mp hker
    have hP0sym := (spectralPinverse_props hL).2.1
    have h1 : spectralKerProj hL u s = spectralKerProj hL s u := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hP0sym s) u
    have h2 : spectralKerProj hL u t = spectralKerProj hL t u := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hP0sym t) u
    rw [h1, h2, hconst s t hst, sub_self]
  calc graphLap W *ᵥ φ
      = (graphLap W * spectralPinverse hL) *ᵥ d := Matrix.mulVec_mulVec d _ _
    _ = (graphLap W * spectralPinverse hL + spectralKerProj hL) *ᵥ d := by
        rw [Matrix.add_mulVec, hP0_d, add_zero]
    _ = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ d := by rw [hsum]
    _ = d := Matrix.one_mulVec d

/-- Discrete harmonic maximum principle on a connected component: if `L φ = e_s - e_t` and
`s, t` lie in the same component, then `φ t ≤ φ x ≤ φ s` for every `x` in that component. -/
lemma harmonic_max_principle {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsWeightedGraph W)
    {s t : Fin n} (hst : sameComp W s t) {φ : Fin n → ℝ}
    (hφ : graphLap W *ᵥ φ = fun x => stdBasis s x - stdBasis t x) :
    ∀ x : Fin n, sameComp W s x → φ t ≤ φ x ∧ φ x ≤ φ s := by
  have hupper : ∀ (a b : Fin n) (ψ : Fin n → ℝ), sameComp W a b →
      graphLap W *ᵥ ψ = (fun x => stdBasis a x - stdBasis b x) →
      ∀ x, sameComp W a x → ψ x ≤ ψ a := by
    intro a b ψ hab hψ x hax
    have hne : (compSet W a).Nonempty := ⟨a, mem_compSet_iff.mpr (sameComp_refl W a)⟩
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (compSet W a) ψ hne
    suffices hma : ψ m ≤ ψ a from le_trans (hm_max x (mem_compSet_iff.mpr hax)) hma
    by_contra hlt
    push_neg at hlt
    have hm_ne_a : m ≠ a := fun heq => by subst heq; linarith
    have hstep_eq : ∀ y z, sameComp W a y → ψ y = ψ m → 0 < W y z → y ≠ a → ψ z = ψ m := by
      intro y z hay hym hyz hya
      have hz_mem : z ∈ compSet W a := mem_compSet_iff.mpr
        (sameComp_trans hay (Relation.ReflTransGen.single hyz))
      have hLz : (graphLap W *ᵥ ψ) y ≤ 0 := by
        rw [hψ]; simp [stdBasis, hya]
        split_ifs <;> norm_num
      rw [graphLap_mulVec_entry] at hLz
      have hterms_nn : ∀ w : Fin n, 0 ≤ W y w * (ψ y - ψ w) := fun w => by
        by_cases hpos : 0 < W y w
        · have hw_mem : w ∈ compSet W a := mem_compSet_iff.mpr
            (sameComp_trans hay (Relation.ReflTransGen.single hpos))
          have hle : ψ w ≤ ψ m := hm_max w hw_mem
          exact mul_nonneg (le_of_lt hpos) (by linarith)
        · have h0 : W y w = 0 := le_antisymm (not_lt.mp hpos) (hW.2.2 y w)
          simp [h0]
      have hsum0 : ∑ w : Fin n, W y w * (ψ y - ψ w) = 0 :=
        le_antisymm hLz (Finset.sum_nonneg fun w _ => hterms_nn w)
      have hz0 : W y z * (ψ y - ψ z) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hterms_nn w).mp hsum0 z (Finset.mem_univ z)
      have hdiff0 : ψ y - ψ z = 0 := (mul_eq_zero.mp hz0).resolve_left (ne_of_gt hyz)
      linarith
    have hprop : ∀ y, sameComp W m y → ψ y = ψ m := by
      intro y hmy
      induction hmy with
      | refl => rfl
      | @tail p q hmp hpq ih =>
        have hap : sameComp W a p :=
          sameComp_trans (mem_compSet_iff.mp hm_mem) hmp
        have hpa : p ≠ a := fun heq => by subst heq; linarith
        exact hstep_eq p q hap ih hpq hpa
    have hma : sameComp W m a := sameComp_symm hW (mem_compSet_iff.mp hm_mem)
    linarith [hprop a hma]
  intro x hsx
  refine ⟨?_, hupper s t φ hst hφ x hsx⟩
  have hneg : graphLap W *ᵥ (fun y => -φ y) = fun y => stdBasis t y - stdBasis s y := by
    ext y
    have hy := congrFun hφ y
    have hl : (graphLap W *ᵥ (fun z => -φ z)) y = -(graphLap W *ᵥ φ) y := by
      simp [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
    rw [hl, hy]; ring
  have htx : sameComp W t x := sameComp_trans (sameComp_symm hW hst) hsx
  linarith [hupper t s (fun y => -φ y) (sameComp_symm hW hst) hneg x htx]

/-- **Theorem 2 (`effective_resistance_and_foster_theorem`)**:
For ANY symmetric nonnegative loopless weighted graph `W : Matrix (Fin n) (Fin n) ℝ`:
1. **Effective Resistance Metric Axioms**: symmetry, nonnegativity, `R_eff(u, v) = 0 ↔ u = v`
   within every connected component, and the **triangle inequality**
   `R_eff(u, w) ≤ R_eff(u, v) + R_eff(v, w)` within every connected component.
2. **Thomson's Dirichlet Energy Minimization Principle**: exact Pythagorean identity proving
   the Ohm's-law flow `f*_{uv} = W_{uv}(φ_u - φ_v)` uniquely achieves minimum power `R_eff(s, t)`
   among all skew-symmetric unit `s-t` flows.
3. **Rayleigh's Monotonicity Law**: `W₁ ≤ W₂` entrywise implies `R_eff₂(s, t) ≤ R_eff₁(s, t)`.
4. **Foster's Theorem**: `½ ∑_{u, v} W_{uv} R_eff(u, v) = trace(L L⁺) = n - numComps W`! -/
theorem effective_resistance_and_foster_theorem {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsWeightedGraph W) :
    (∀ u v, effRes hW u v = effRes hW v u) ∧
    (∀ u v, 0 ≤ effRes hW u v) ∧
    (∀ u v, sameComp W u v → (effRes hW u v = 0 ↔ u = v)) ∧
    (∀ u v w, sameComp W u v → sameComp W v w →
      effRes hW u w ≤ effRes hW u v + effRes hW v w) ∧
    (∀ s t, sameComp W s t → ∀ f : Matrix (Fin n) (Fin n) ℝ,
      (∀ u v, f u v = -f v u) →
      (∀ u v, W u v = 0 → f u v = 0) →
      (∀ x, ∑ y : Fin n, f x y = stdBasis s x - stdBasis t x) →
      let φ := spectralPinverse (graphLap_isHermitian hW) *ᵥ
        (fun x => stdBasis s x - stdBasis t x)
      let fStar : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun u v => W u v * (φ u - φ v)
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W u v = 0 then 0 else (f u v) ^ 2 / W u v) =
        effRes hW s t + (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W u v = 0 then 0 else (f u v - fStar u v) ^ 2 / W u v) ∧
      effRes hW s t ≤ (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W u v = 0 then 0 else (f u v) ^ 2 / W u v)) ∧
    (∀ W₂ : Matrix (Fin n) (Fin n) ℝ, ∀ hW₂ : IsWeightedGraph W₂,
      (∀ u v, W u v ≤ W₂ u v) →
      ∀ s t, sameComp W s t → effRes hW₂ s t ≤ effRes hW s t) ∧
    ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, W u v * effRes hW u v =
      Matrix.trace (graphLap W * spectralPinverse (graphLap_isHermitian hW)) ∧
     (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, W u v * effRes hW u v =
      (n : ℝ) - (numComps W : ℝ)) := by
  set hL := graphLap_isHermitian hW
  set Lp := spectralPinverse hL
  obtain ⟨hLpsym, _, _, _, _, _, _, htr⟩ := spectralPinverse_props hL
  have hEff_eq_volt : ∀ u v, sameComp W u v →
      effRes hW u v =
        (Lp *ᵥ (fun x => stdBasis u x - stdBasis v x)) u -
        (Lp *ᵥ (fun x => stdBasis u x - stdBasis v x)) v := by
    intro u v _
    change dotProduct (fun x => stdBasis u x - stdBasis v x)
      (Lp *ᵥ (fun x => stdBasis u x - stdBasis v x)) = _
    simp only [dotProduct, stdBasis, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hThomson : ∀ s t, sameComp W s t → ∀ f : Matrix (Fin n) (Fin n) ℝ,
      (∀ u v, f u v = -f v u) →
      (∀ u v, W u v = 0 → f u v = 0) →
      (∀ x, ∑ y : Fin n, f x y = stdBasis s x - stdBasis t x) →
      let φ := Lp *ᵥ (fun x => stdBasis s x - stdBasis t x)
      let fStar : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun u v => W u v * (φ u - φ v)
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W u v = 0 then 0 else (f u v) ^ 2 / W u v) =
        effRes hW s t + (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W u v = 0 then 0 else (f u v - fStar u v) ^ 2 / W u v) ∧
      effRes hW s t ≤ (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W u v = 0 then 0 else (f u v) ^ 2 / W u v) := by
    intro s t hst f hfskew hfsupp hfcons φ fStar
    have hLφ : graphLap W *ᵥ φ = fun x => stdBasis s x - stdBasis t x :=
      graphLap_pinv_voltage hW hst
    have hstar_en : (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
        (if W u v = 0 then 0 else (fStar u v) ^ 2 / W u v) = effRes hW s t := by
      have hpt : ∀ u v, (if W u v = 0 then 0 else (fStar u v) ^ 2 / W u v) =
          W u v * (φ u - φ v) ^ 2 := by
        intro u v
        by_cases h0 : W u v = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte, fStar, Matrix.of_apply]
          field_simp [h0]
      simp_rw [hpt]
      rw [← graphLap_quad_eq_dirichlet hW φ, hLφ]
      unfold effRes
      rw [dotProduct_comm]
    have hcross : ∑ u : Fin n, ∑ v : Fin n,
        (if W u v = 0 then 0 else (f u v - fStar u v) * (φ u - φ v)) = 0 := by
      have hpt : ∀ u v, (if W u v = 0 then 0 else (f u v - fStar u v) * (φ u - φ v)) =
          (f u v - fStar u v) * (φ u - φ v) := by
        intro u v
        by_cases h0 : W u v = 0
        · simp [h0, hfsupp u v h0, fStar]
        · simp [h0]
      simp_rw [hpt]
      have hskew_g : ∀ u v, f u v - fStar u v = -(f v u - fStar v u) := by
        intro u v
        have h1 := hfskew u v
        simp only [fStar, Matrix.of_apply]
        rw [hW.1 v u]; linarith
      have hrow_g : ∀ u, ∑ v : Fin n, (f u v - fStar u v) = 0 := by
        intro u
        rw [Finset.sum_sub_distrib, hfcons u]
        have hs : ∑ v : Fin n, fStar u v = (graphLap W *ᵥ φ) u := by
          simp [fStar, graphLap_mulVec_entry]
        rw [hs, hLφ, sub_self]
      have hsplit : ∑ u : Fin n, ∑ v : Fin n, (f u v - fStar u v) * (φ u - φ v) =
          (∑ u : Fin n, φ u * ∑ v : Fin n, (f u v - fStar u v)) +
          (∑ v : Fin n, φ v * ∑ u : Fin n, (f v u - fStar v u)) := by
        conv_lhs => simp only [mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ u : Fin n, ∑ v : Fin n, (f u v - fStar u v) * φ u =
            ∑ u : Fin n, φ u * ∑ v : Fin n, (f u v - fStar u v) :=
          Finset.sum_congr rfl fun u _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ => by ring
        have h2 : -(∑ u : Fin n, ∑ v : Fin n, (f u v - fStar u v) * φ v) =
            ∑ v : Fin n, φ v * ∑ u : Fin n, (f v u - fStar v u) := by
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun u _ => by rw [hskew_g u v]; ring
        rw [h1, sub_eq_add_neg, h2]
      rw [hsplit]
      have hz1 : ∀ u, φ u * (∑ v : Fin n, f u v - ∑ v : Fin n, fStar u v) = 0 := fun u => by
        rw [← Finset.sum_sub_distrib, hrow_g u, mul_zero]
      simp [hz1]
    have hpyth : (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W u v = 0 then 0 else (f u v) ^ 2 / W u v) =
        (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W u v = 0 then 0 else (fStar u v) ^ 2 / W u v) +
        (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W u v = 0 then 0 else (f u v - fStar u v) ^ 2 / W u v) +
        ∑ u : Fin n, ∑ v : Fin n,
          (if W u v = 0 then 0 else (f u v - fStar u v) * (φ u - φ v)) := by
      have hpt : ∀ u v,
          (if W u v = 0 then (0 : ℝ) else (f u v) ^ 2 / W u v) =
          (if W u v = 0 then 0 else (fStar u v) ^ 2 / W u v) +
          (if W u v = 0 then 0 else (f u v - fStar u v) ^ 2 / W u v) +
          2 * (if W u v = 0 then 0 else (f u v - fStar u v) * (φ u - φ v)) := by
        intro u v
        by_cases h0 : W u v = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte, fStar, Matrix.of_apply]
          field_simp [h0]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have heq : (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W u v = 0 then 0 else (f u v) ^ 2 / W u v) =
        effRes hW s t + (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W u v = 0 then 0 else (f u v - fStar u v) ^ 2 / W u v) := by
      rw [hpyth, hstar_en, hcross, add_zero]
    refine ⟨heq, ?_⟩
    have hnn : 0 ≤ ∑ u : Fin n, ∑ v : Fin n,
        (if W u v = 0 then 0 else (f u v - fStar u v) ^ 2 / W u v) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
        split_ifs
        · exact le_refl 0
        · exact div_nonneg (sq_nonneg _) (hW.2.2 u v)
    linarith
  refine ⟨?_, ?_, ?_, ?_, hThomson, ?_, ?_⟩
  -- 1. Symmetry
  · intro u v
    have hneg : (fun x => stdBasis v x - stdBasis u x) =
        -(fun x => stdBasis u x - stdBasis v x) := by ext x; simp
    change dotProduct (fun x => stdBasis u x - stdBasis v x)
      (Lp *ᵥ (fun x => stdBasis u x - stdBasis v x)) =
      dotProduct (fun x => stdBasis v x - stdBasis u x)
      (Lp *ᵥ (fun x => stdBasis v x - stdBasis u x))
    rw [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  -- 2. Nonnegativity
  · intro u v
    exact spectralPinverse_psd hW _
  -- 3. Definiteness on each connected component
  · intro u v huv
    constructor
    · intro h0
      have hLφ := graphLap_pinv_voltage hW huv
      set φ := Lp *ᵥ (fun x => stdBasis u x - stdBasis v x)
      have hd : dotProduct φ (graphLap W *ᵥ φ) = 0 := by
        rw [hLφ]
        have : dotProduct φ (fun x => stdBasis u x - stdBasis v x) = effRes hW u v := by
          unfold effRes; rw [dotProduct_comm]
        linarith
      have hker : graphLap W *ᵥ φ = 0 := by
        rw [graphLap_quad_eq_dirichlet hW] at hd
        have hsum0 : ∑ a : Fin n, ∑ b : Fin n, W a b * (φ a - φ b) ^ 2 = 0 := by linarith
        refine (graphLap_mulVec_eq_zero_iff hW φ).mpr fun a b hab => ?_
        have hedge : ∀ p q, 0 < W p q → φ p = φ q := fun p q hpq => by
          have hp0 : ∑ q' : Fin n, W p q' * (φ p - φ q') ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun p' _ =>
              Finset.sum_nonneg fun q' _ => mul_nonneg (hW.2.2 p' q') (sq_nonneg _)).mp
              hsum0 p (Finset.mem_univ p)
          have hpq0 : W p q * (φ p - φ q) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun q' _ =>
              mul_nonneg (hW.2.2 p q') (sq_nonneg _)).mp hp0 q (Finset.mem_univ q)
          linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hpq0).resolve_left (ne_of_gt hpq))]
        induction hab with
        | refl => rfl
        | tail _ hstep ih => exact ih.trans (hedge _ _ hstep)
      rw [hLφ] at hker
      by_contra hne
      have hu := congrFun hker u
      simp [stdBasis, hne] at hu
    · intro heq; subst heq; simp [effRes]
  -- 4. Triangle inequality within each connected component
  · intro u v w huv hvw
    have huw : sameComp W u w := sameComp_trans huv hvw
    set φ₁ := Lp *ᵥ (fun x => stdBasis u x - stdBasis v x)
    set φ₂ := Lp *ᵥ (fun x => stdBasis v x - stdBasis w x)
    have hsplit : Lp *ᵥ (fun x => stdBasis u x - stdBasis w x) = fun x => φ₁ x + φ₂ x := by
      have hd : (fun x => stdBasis u x - stdBasis w x) =
          (fun x => stdBasis u x - stdBasis v x) + (fun x => stdBasis v x - stdBasis w x) := by
        ext x; simp
      rw [hd, Matrix.mulVec_add]; rfl
    have hm1 := harmonic_max_principle hW huv (graphLap_pinv_voltage hW huv) w huw
    have hm2 := harmonic_max_principle hW hvw (graphLap_pinv_voltage hW hvw) u
      (sameComp_symm hW huv)
    rw [hEff_eq_volt u w huw, hsplit, hEff_eq_volt u v huv, hEff_eq_volt v w hvw]
    linarith [hm1.1, hm2.2]
  -- 6. Rayleigh's monotonicity law (via Thomson!)
  · intro W₂ hW₂ hle s t hst
    have hst₂ : sameComp W₂ s t := by
      induction hst with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.tail ih (lt_of_lt_of_le hstep (hle _ _))
    set φ₁ := Lp *ᵥ (fun x => stdBasis s x - stdBasis t x)
    let fStar : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun u v => W u v * (φ₁ u - φ₁ v)
    have hsupp : ∀ u v, W₂ u v = 0 → fStar u v = 0 := fun u v h20 => by
      have h10 : W u v = 0 := le_antisymm (by linarith [hle u v]) (hW.2.2 u v)
      simp [fStar, h10]
    have hcons : ∀ x, ∑ y : Fin n, fStar x y = stdBasis s x - stdBasis t x := fun x => by
      have h1 : ∑ y : Fin n, fStar x y = (graphLap W *ᵥ φ₁) x := by
        simp [fStar, graphLap_mulVec_entry]
      rw [h1, graphLap_pinv_voltage hW hst]
    have hL₂_φ := graphLap_pinv_voltage hW₂ hst₂
    have hle_pt : ∀ u v,
        (if W₂ u v = 0 then (0 : ℝ) else (fStar u v) ^ 2 / W₂ u v) ≤
        W u v * (φ₁ u - φ₁ v) ^ 2 := by
      intro u v
      by_cases h20 : W₂ u v = 0
      · simp only [h20, ↓reduceIte]
        exact mul_nonneg (hW.2.2 u v) (sq_nonneg _)
      · simp only [h20, ↓reduceIte, fStar, Matrix.of_apply]
        have h2pos : 0 < W₂ u v := lt_of_le_of_ne (hW₂.2.2 u v) (Ne.symm h20)
        rw [div_le_iff₀ h2pos]
        have : W u v * (W u v * (φ₁ u - φ₁ v) ^ 2) ≤ W₂ u v * (W u v * (φ₁ u - φ₁ v) ^ 2) :=
          mul_le_mul_of_nonneg_right (hle u v) (mul_nonneg (hW.2.2 u v) (sq_nonneg _))
        linarith
    -- Invoke Thomson principle for `W₂` directly!
    set φ₂ := spectralPinverse (graphLap_isHermitian hW₂) *ᵥ
      (fun x => stdBasis s x - stdBasis t x)
    let fStar₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun u v => W₂ u v * (φ₂ u - φ₂ v)
    have hcross₂ : ∑ u : Fin n, ∑ v : Fin n,
        (if W₂ u v = 0 then 0 else (fStar u v - fStar₂ u v) * (φ₂ u - φ₂ v)) = 0 := by
      have hpt : ∀ u v, (if W₂ u v = 0 then 0 else (fStar u v - fStar₂ u v) * (φ₂ u - φ₂ v)) =
          (fStar u v - fStar₂ u v) * (φ₂ u - φ₂ v) := fun u v => by
        by_cases h0 : W₂ u v = 0
        · simp [h0, hsupp u v h0, fStar₂]
        · simp [h0]
      simp_rw [hpt]
      have hskew_g : ∀ u v, fStar u v - fStar₂ u v = -(fStar v u - fStar₂ v u) := by
        intro u v; simp [fStar, fStar₂, hW.1 v u, hW₂.1 v u]; ring
      have hrow_g : ∀ u, ∑ v : Fin n, (fStar u v - fStar₂ u v) = 0 := fun u => by
        rw [Finset.sum_sub_distrib, hcons u]
        have : ∑ v : Fin n, fStar₂ u v = (graphLap W₂ *ᵥ φ₂) u := by
          simp [fStar₂, graphLap_mulVec_entry]
        rw [this, hL₂_φ, sub_self]
      have hsp : ∑ u : Fin n, ∑ v : Fin n, (fStar u v - fStar₂ u v) * (φ₂ u - φ₂ v) =
          (∑ u : Fin n, φ₂ u * ∑ v : Fin n, (fStar u v - fStar₂ u v)) +
          (∑ v : Fin n, φ₂ v * ∑ u : Fin n, (fStar v u - fStar₂ v u)) := by
        conv_lhs => simp only [mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ u : Fin n, ∑ v : Fin n, (fStar u v - fStar₂ u v) * φ₂ u =
            ∑ u : Fin n, φ₂ u * ∑ v : Fin n, (fStar u v - fStar₂ u v) :=
          Finset.sum_congr rfl fun u _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
        have h2 : -(∑ u : Fin n, ∑ v : Fin n, (fStar u v - fStar₂ u v) * φ₂ v) =
            ∑ v : Fin n, φ₂ v * ∑ u : Fin n, (fStar v u - fStar₂ v u) := by
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun u _ => by rw [hskew_g u v]; ring
        rw [h1, sub_eq_add_neg, h2]
      rw [hsp]
      have hz1 : ∀ u, φ₂ u * (∑ v : Fin n, fStar u v - ∑ v : Fin n, fStar₂ u v) = 0 := fun u => by
        rw [← Finset.sum_sub_distrib, hrow_g u, mul_zero]
      simp [hz1]
    have hpyth₂ : (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W₂ u v = 0 then 0 else (fStar u v) ^ 2 / W₂ u v) =
        effRes hW₂ s t + (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W₂ u v = 0 then 0 else (fStar u v - fStar₂ u v) ^ 2 / W₂ u v) := by
      have hstar₂_en : (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          (if W₂ u v = 0 then 0 else (fStar₂ u v) ^ 2 / W₂ u v) = effRes hW₂ s t := by
        have hpt : ∀ u v, (if W₂ u v = 0 then 0 else (fStar₂ u v) ^ 2 / W₂ u v) =
            W₂ u v * (φ₂ u - φ₂ v) ^ 2 := fun u v => by
          by_cases h0 : W₂ u v = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte, fStar₂, Matrix.of_apply]; field_simp [h0]
        simp_rw [hpt]
        rw [← graphLap_quad_eq_dirichlet hW₂ φ₂, hL₂_φ]
        unfold effRes; rw [dotProduct_comm]
      have hpt : ∀ u v,
          (if W₂ u v = 0 then (0 : ℝ) else (fStar u v) ^ 2 / W₂ u v) =
          (if W₂ u v = 0 then 0 else (fStar₂ u v) ^ 2 / W₂ u v) +
          (if W₂ u v = 0 then 0 else (fStar u v - fStar₂ u v) ^ 2 / W₂ u v) +
          2 * (if W₂ u v = 0 then 0 else (fStar u v - fStar₂ u v) * (φ₂ u - φ₂ v)) := fun u v => by
        by_cases h0 : W₂ u v = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte, fStar₂, Matrix.of_apply]; field_simp [h0]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith [hstar₂_en, hcross₂]
    have hnn₂ : 0 ≤ ∑ u : Fin n, ∑ v : Fin n,
        (if W₂ u v = 0 then 0 else (fStar u v - fStar₂ u v) ^ 2 / W₂ u v) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
        split_ifs
        · exact le_refl 0
        · exact div_nonneg (sq_nonneg _) (hW₂.2.2 u v)
    have hsum_le : ∑ u : Fin n, ∑ v : Fin n,
          (if W₂ u v = 0 then 0 else (fStar u v) ^ 2 / W₂ u v) ≤
        ∑ u : Fin n, ∑ v : Fin n, W u v * (φ₁ u - φ₁ v) ^ 2 :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hle_pt u v
    have hstar₁ : (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, W u v * (φ₁ u - φ₁ v) ^ 2 =
        effRes hW s t := by
      rw [← graphLap_quad_eq_dirichlet hW φ₁, graphLap_pinv_voltage hW hst]
      unfold effRes; rw [dotProduct_comm]
    linarith
  -- 7. Foster's Theorem
  · have hfoster_tr : (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, W u v * effRes hW u v =
        Matrix.trace (graphLap W * Lp) := by
      have hre : ∀ u v, effRes hW u v = Lp u u - 2 * Lp u v + Lp v v := by
        intro u v
        have hvu : Lp v u = Lp u v := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hLpsym u) v
        change dotProduct (fun x => stdBasis u x - stdBasis v x)
          (Lp *ᵥ (fun x => stdBasis u x - stdBasis v x)) = _
        have hmv : ∀ a, (Lp *ᵥ (fun x => stdBasis u x - stdBasis v x)) a = Lp a u - Lp a v := by
          intro a; simp [Matrix.mulVec, dotProduct, stdBasis, mul_sub]
        calc dotProduct (fun x => stdBasis u x - stdBasis v x)
              (Lp *ᵥ (fun x => stdBasis u x - stdBasis v x))
            = (Lp *ᵥ (fun x => stdBasis u x - stdBasis v x)) u -
              (Lp *ᵥ (fun x => stdBasis u x - stdBasis v x)) v := by
              simp only [dotProduct, stdBasis, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
                zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          _ = (Lp u u - Lp u v) - (Lp v u - Lp v v) := by rw [hmv u, hmv v]
          _ = Lp u u - 2 * Lp u v + Lp v v := by rw [hvu]; ring
      simp_rw [hre, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hs1 : ∑ u : Fin n, ∑ v : Fin n, W u v * Lp v v =
          ∑ u : Fin n, ∑ v : Fin n, W u v * Lp u u := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [hW.1 u v]
      rw [hs1]
      have htr_exp : Matrix.trace (graphLap W * Lp) =
          (∑ u : Fin n, ∑ v : Fin n, W u v * Lp u u) -
          ∑ u : Fin n, ∑ v : Fin n, W u v * Lp v u := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, graphLap, Matrix.sub_apply,
          Matrix.diagonal_apply, sub_mul, Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single u]
        · simp [Finset.sum_mul]
        · intro v _ hvu; simp [Ne.symm hvu]
        · intro h; exact absurd (Finset.mem_univ u) h
      have hvu_sum : ∑ u : Fin n, ∑ v : Fin n, W u v * (2 * Lp u v) =
          2 * ∑ u : Fin n, ∑ v : Fin n, W u v * Lp v u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hvu : Lp v u = Lp u v := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hLpsym u) v
        rw [hvu]; ring
      rw [htr_exp, hvu_sum]; ring
    refine ⟨hfoster_tr, ?_⟩
    rw [hfoster_tr]
    have hpc := trace_spectralKerProj_eq_numComps hW
    linarith [htr, hpc]

/-! ### 4. Concrete Witnesses: Complete Graph `K_n`, Cycle `C_4`, and Bipartite `K_{3,3}` -/

/-- Complete graph `K_n` adjacency matrix (`1` off-diagonal, `0` diagonal). -/
def completeAdj (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun u v => if u = v then 0 else 1

/-- Cycle `C_4` adjacency matrix (`0-1-2-3-0`). -/
def cycle4Adj : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun u v =>
    if (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val then 1 else 0

/-- Complete bipartite graph `K_{3,3}` adjacency matrix (`{0,1,2}` ↔ `{3,4,5}`). -/
def k33Adj : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun u v => if (u.val < 3) = (v.val < 3) then 0 else 1

/-- **Theorem 3 (`spectral_graph_a47_witness`)**:
Exact spectral, resistance, Foster, Hoffman, and EML-sharpness witnesses:
1. **Complete graph `K_n` (`n ≥ 2`)**: `L⁺ = (1/n²) L`, `R_eff(u, v) = 2/n` (`u ≠ v`),
   Foster sum `= n - 1`, spectral bound `λ = 1` on `𝟏⊥`, and Hoffman `α(K_n) ≤ 1`!
2. **Cycle `C_4`**: exact `R_eff(0, 1) = 3/4`, `R_eff(0, 2) = 1`, Foster sum `= 3`,
   and bipartite eigenvalue `-2` (`⟪v, A v⟫ = -2 ‖v‖²`).
3. **Bipartite `K_{3,3}`**: exact `R_eff(0, 3) = 5/9`, Foster sum `= 5`,
   **sharp EML equality** `|e(S, T) - (d/n)|S||T|| = 9/2 = 3 √(3·3·(1/2)·(1/2))` with
   `λ = 3 = max(λ₂, |λ_min|)`, AND concrete **refutation** that `λ₂ = 0` fails (`9/2 > 0`)! -/
theorem spectral_graph_a47_witness :
    (∀ (n : ℕ) (hn : 2 ≤ n),
      let W := completeAdj n
      have hW : IsWeightedGraph W := by
        refine ⟨?_, ?_, ?_⟩
        · intro u v; simp [W, completeAdj, eq_comm]
        · intro u; simp [W, completeAdj]
        · intro u v; simp [W, completeAdj]; split_ifs <;> norm_num
      IsRegularAdj W ((n : ℝ) - 1) ∧
      (∀ z : Fin n → ℝ, ∑ u, z u = 0 → |quadBilin W z z| ≤ 1 * normSq z) ∧
      (∀ u v : Fin n, u ≠ v → effRes hW u v = 2 / (n : ℝ)) ∧
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, W u v * effRes hW u v = (n : ℝ) - 1 ∧
      ∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, W u v = 0) → (S.card : ℝ) ≤ 1) ∧
    (have hC4 : IsWeightedGraph cycle4Adj := by
        refine ⟨?_, ?_, ?_⟩
        · intro u v; simp [cycle4Adj, or_comm]
        · intro u; fin_cases u <;> norm_num [cycle4Adj]
        · intro u v; simp [cycle4Adj]; split_ifs <;> norm_num
      effRes hC4 0 1 = 3 / 4 ∧
      effRes hC4 0 2 = 1 ∧
      (1 / 2 : ℝ) * ∑ u : Fin 4, ∑ v : Fin 4, cycle4Adj u v * effRes hC4 u v = 3 ∧
      quadBilin cycle4Adj ![1, -1, 1, -1] ![1, -1, 1, -1] = -2 * normSq ![1, -1, 1, -1]) ∧
    (have hK33 : IsWeightedGraph k33Adj := by
        refine ⟨?_, ?_, ?_⟩
        · intro u v; simp [k33Adj, iff_comm]
        · intro u; simp [k33Adj]
        · intro u v; simp [k33Adj]; split_ifs <;> norm_num
      let S : Finset (Fin 6) := {0, 1, 2}
      let T : Finset (Fin 6) := {3, 4, 5}
      IsRegularAdj k33Adj 3 ∧
      effRes hK33 0 3 = 5 / 9 ∧
      (1 / 2 : ℝ) * ∑ u : Fin 6, ∑ v : Fin 6, k33Adj u v * effRes hK33 u v = 5 ∧
      edgeWeight k33Adj S T - (3 / 6 : ℝ) * (S.card : ℝ) * (T.card : ℝ) = 9 / 2 ∧
      (∀ z : Fin 6 → ℝ, ∑ u, z u = 0 → quadBilin k33Adj z z ≤ 0 * normSq z) ∧
      (3 : ℝ) * Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
        (1 - (S.card : ℝ) / 6) * (1 - (T.card : ℝ) / 6)) = 9 / 2 ∧
      0 * Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
        (1 - (S.card : ℝ) / 6) * (1 - (T.card : ℝ) / 6)) <
        |edgeWeight k33Adj S T - (3 / 6 : ℝ) * (S.card : ℝ) * (T.card : ℝ)|) := by
  refine ⟨?_, ?_, ?_⟩
  -- 1. Complete graph K_n (all n ≥ 2)
  · intro n hn
    have hW : IsWeightedGraph (completeAdj n) := by
      refine ⟨?_, ?_, ?_⟩
      · intro u v; simp [completeAdj, eq_comm]
      · intro u; simp [completeAdj]
      · intro u v; simp [completeAdj]; split_ifs <;> norm_num
    have hn_pos : 0 < n := by omega
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hreg : IsRegularAdj (completeAdj n) ((n : ℝ) - 1) := by
      refine ⟨hW.1, fun u => ?_⟩
      simp only [completeAdj, Matrix.of_apply]
      have hflip : ∑ v : Fin n, (if u = v then (0 : ℝ) else 1) =
          ∑ v : Fin n, (if u ≠ v then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun v _ => by by_cases h : u = v <;> simp [h]
      rw [hflip, ← Finset.sum_filter]
      have hcard : (Finset.univ.filter (fun v : Fin n => u ≠ v)).card = n - 1 := by
        have : Finset.univ.filter (fun v : Fin n => u ≠ v) = Finset.univ.erase u := by
          ext v; simp [ne_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_sub (by omega), Nat.cast_one]
    have hquad_kn : ∀ z : Fin n → ℝ, ∑ u, z u = 0 →
        quadBilin (completeAdj n) z z = -normSq z := by
      intro z hz
      unfold quadBilin completeAdj normSq
      have hinner : ∀ u : Fin n,
          ∑ v : Fin n, z u * (if u = v then (0 : ℝ) else 1) * z v = -(z u) ^ 2 := by
        intro u
        have h1 : ∑ v : Fin n, z u * (if u = v then (0 : ℝ) else 1) * z v + (z u) ^ 2 =
            z u * ∑ v : Fin n, z v := by
          rw [Finset.mul_sum]
          have : (z u) ^ 2 = ∑ v : Fin n, if u = v then z u * z v else 0 := by
            rw [Finset.sum_eq_single u]
            · simp [sq]
            · intro v _ hvu; simp [Ne.symm hvu]
            · intro h; exact absurd (Finset.mem_univ u) h
          rw [this, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => by by_cases h : u = v <;> simp [h]
        rw [hz, mul_zero] at h1; linarith
      simp_rw [Matrix.of_apply, hinner, Finset.sum_neg_distrib]
    have hspec : ∀ z : Fin n → ℝ, ∑ u, z u = 0 →
        |quadBilin (completeAdj n) z z| ≤ 1 * normSq z := fun z hz => by
      rw [hquad_kn z hz, abs_neg, one_mul,
        abs_of_nonneg (Finset.sum_nonneg fun u _ => sq_nonneg _)]
    have hL_eq : graphLap (completeAdj n) =
        Matrix.of fun u v => if u = v then (n : ℝ) - 1 else -1 := by
      ext u v
      simp only [graphLap, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]
      have hd : ∑ t : Fin n, completeAdj n u t = (n : ℝ) - 1 := hreg.2 u
      rw [hd]
      by_cases h : u = v <;> simp [h, completeAdj]
    have hL_sq : graphLap (completeAdj n) * graphLap (completeAdj n) =
        (n : ℝ) • graphLap (completeAdj n) := by
      ext u v
      simp only [Matrix.mul_apply, hL_eq, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      have hterm : ∀ k : Fin n,
          (if u = k then (n : ℝ) - 1 else -1) * (if k = v then (n : ℝ) - 1 else -1) =
            1 + (if k = u then -(n : ℝ) else 0) + (if k = v then -(n : ℝ) else 0) +
            (if u = v ∧ k = u then (n : ℝ) ^ 2 else 0) := by
        intro k
        by_cases h1 : k = u <;> by_cases h2 : k = v
        · subst h1; subst h2; simp; ring
        · subst h1; simp [h2]; ring
        · subst h2; simp [h1, Ne.symm h1]; ring
        · simp [h1, h2, Ne.symm h1]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq']
      by_cases huv : u = v
      · subst huv; simp; ring
      · simp [huv]
    let M : Matrix (Fin n) (Fin n) ℝ := ((n : ℝ) ^ 2)⁻¹ • graphLap (completeAdj n)
    have hM_eq : M = spectralPinverse (graphLap_isHermitian hW) := by
      refine spectralPinverse_unique (graphLap_isHermitian hW) ?_ ?_ ?_ ?_
      · ext u v; simp only [M, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
          graphLap_symm hW v u]
      · simp [M]
      · calc graphLap (completeAdj n) * M * graphLap (completeAdj n)
            = ((n : ℝ) ^ 2)⁻¹ • (graphLap (completeAdj n) * graphLap (completeAdj n) *
                graphLap (completeAdj n)) := by simp [M]
          _ = ((n : ℝ) ^ 2)⁻¹ • ((n : ℝ) • ((n : ℝ) • graphLap (completeAdj n))) := by
              rw [hL_sq, Matrix.smul_mul, hL_sq]
          _ = graphLap (completeAdj n) := by
              rw [smul_smul, smul_smul]; field_simp [hn']; simp
      · calc M * graphLap (completeAdj n) * M
            = (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) ^ 2)⁻¹) •
                (graphLap (completeAdj n) * graphLap (completeAdj n) *
                  graphLap (completeAdj n)) := by simp [M, smul_smul]
          _ = (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) ^ 2)⁻¹) •
                ((n : ℝ) • ((n : ℝ) • graphLap (completeAdj n))) := by
              rw [hL_sq, Matrix.smul_mul, hL_sq]
          _ = M := by
              simp only [M, smul_smul]; congr 1; field_simp [hn']
    have hReff : ∀ u v : Fin n, u ≠ v → effRes hW u v = 2 / (n : ℝ) := by
      intro u v huv
      unfold effRes
      rw [← hM_eq]
      have hvu : M v u = M u v := by simp [M, graphLap_symm hW v u]
      have hmv : ∀ a, (M *ᵥ (fun x => stdBasis u x - stdBasis v x)) a = M a u - M a v := by
        intro a; simp [Matrix.mulVec, dotProduct, stdBasis, mul_sub]
      have hcalc : dotProduct (fun x => stdBasis u x - stdBasis v x)
          (M *ᵥ (fun x => stdBasis u x - stdBasis v x)) = M u u - 2 * M u v + M v v := by
        calc dotProduct (fun x => stdBasis u x - stdBasis v x)
              (M *ᵥ (fun x => stdBasis u x - stdBasis v x))
            = (M *ᵥ (fun x => stdBasis u x - stdBasis v x)) u -
              (M *ᵥ (fun x => stdBasis u x - stdBasis v x)) v := by
              simp only [dotProduct, stdBasis, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
                zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          _ = (M u u - M u v) - (M v u - M v v) := by rw [hmv u, hmv v]
          _ = M u u - 2 * M u v + M v v := by rw [hvu]; ring
      rw [hcalc]
      simp [M, hL_eq, huv]
      field_simp [hn']; ring
    have hfoster : (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
        completeAdj n u v * effRes hW u v = (n : ℝ) - 1 := by
      have hconn : ∀ u v : Fin n, sameComp (completeAdj n) u v := fun u v => by
        by_cases h : u = v
        · subst h; exact sameComp_refl _ _
        · exact Relation.ReflTransGen.single (by simp [completeAdj, h])
      have hnc : numComps (completeAdj n) = 1 := by
        classical
        unfold numComps
        have h0 : Finset.univ.image (compSet (completeAdj n)) =
            {compSet (completeAdj n) ⟨0, hn_pos⟩} := by
          ext C; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨u, rfl⟩; exact compSet_eq_of_sameComp hW (hconn u ⟨0, hn_pos⟩)
          · rintro rfl; exact ⟨⟨0, hn_pos⟩, rfl⟩
        rw [h0, Finset.card_singleton]
      rw [(effective_resistance_and_foster_theorem (completeAdj n) hW).2.2.2.2.2.2.2, hnc]
      norm_num
    have hhoff : ∀ S : Finset (Fin n), (∀ u ∈ S, ∀ v ∈ S, completeAdj n u v = 0) →
        (S.card : ℝ) ≤ 1 := by
      intro S hInd
      have hd_pos : 0 < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hb := ((expander_mixing_and_alon_boppana.2.2.1 hn_pos (completeAdj n)
        ((n : ℝ) - 1) (-1) hreg hd_pos (by linarith) (fun z hz => by
          rw [hquad_kn z hz]; linarith)).2) S hInd
      have : (n : ℝ) * -(-1) / ((n : ℝ) - 1 - -1) = 1 := by field_simp [hn']; ring
      linarith
    exact ⟨hreg, hspec, hReff, hfoster, hhoff⟩
  -- 2. Cycle C_4 (zero vecCons heartbeats via Matrix.of!)
  · have hC4 : IsWeightedGraph cycle4Adj := by
      refine ⟨?_, ?_, ?_⟩
      · intro u v; simp [cycle4Adj, or_comm]
      · intro u; fin_cases u <;> norm_num [cycle4Adj]
      · intro u v; simp [cycle4Adj]; split_ifs <;> norm_num
    let L4 : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun u v =>
        if u = v then 2 else if u.val % 2 = v.val % 2 then 0 else -1
    let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun u v =>
        if u = v then 5 / 16 else if u.val % 2 = v.val % 2 then -3 / 16 else -1 / 16
    have hL4 : graphLap cycle4Adj = L4 := by
      have hdeg : ∀ u : Fin 4, ∑ v : Fin 4, (if (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
          then (1 : ℤ) else 0) = 2 := by decide
      ext u v
      have hd : ∑ w : Fin 4, cycle4Adj u w = 2 := by
        have h := congrArg (fun k : ℤ => (k : ℝ)) (hdeg u)
        simpa [cycle4Adj] using h
      simp only [graphLap, Matrix.sub_apply, Matrix.diagonal_apply, L4, Matrix.of_apply,
        cycle4Adj]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte]
        have hd' : (∑ v : Fin 4, if (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
            then (1 : ℝ) else 0) = 2 := by simpa [cycle4Adj] using hd
        have hdiag0 : (if (u.val + 1) % 4 = u.val ∨ (u.val + 1) % 4 = u.val
            then (1 : ℝ) else 0) = 0 := by simpa [cycle4Adj] using hC4.2.1 u
        rw [hd', hdiag0, sub_zero]
      · simp only [huv, ↓reduceIte]
        have hcheck : ∀ a b : Fin 4, a ≠ b →
            (if (a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val then (1 : ℤ) else 0) =
            (if a.val % 2 = b.val % 2 then 0 else 1) := by decide
        have hc := congrArg (fun k : ℤ => -(k : ℝ)) (hcheck u v huv)
        by_cases hp : u.val % 2 = v.val % 2 <;>
          by_cases he : (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val <;>
          simp [hp, he] at hc ⊢
    have hM4_eq : M4 = spectralPinverse (graphLap_isHermitian hC4) := by
      have hL4z : ∀ u v : Fin 4, L4 u v =
          ((if u = v then (2 : ℤ) else if u.val % 2 = v.val % 2 then 0 else -1 : ℤ) : ℝ) := by
        intro u v; simp only [L4, Matrix.of_apply]; split_ifs <;> norm_num
      have hM4z : ∀ u v : Fin 4, M4 u v = (1 / 16 : ℝ) *
          ((if u = v then (5 : ℤ) else if u.val % 2 = v.val % 2 then -3 else -1 : ℤ) : ℝ) := by
        intro u v; simp only [M4, Matrix.of_apply]; split_ifs <;> norm_num
      let l4i : Fin 4 → Fin 4 → ℤ := fun u v =>
        if u = v then 2 else if u.val % 2 = v.val % 2 then 0 else -1
      let m4i : Fin 4 → Fin 4 → ℤ := fun u v =>
        if u = v then 5 else if u.val % 2 = v.val % 2 then -3 else -1
      let p4i : Fin 4 → Fin 4 → ℤ := fun u v => if u = v then 12 else -4
      have hlm_i : ∀ u v : Fin 4, ∑ k : Fin 4, l4i u k * m4i k v = p4i u v := by decide
      have hml_i : ∀ u v : Fin 4, ∑ k : Fin 4, m4i u k * l4i k v = p4i u v := by decide
      have hpl_i : ∀ u v : Fin 4, ∑ k : Fin 4, p4i u k * l4i k v = 16 * l4i u v := by decide
      have hpm_i : ∀ u v : Fin 4, ∑ k : Fin 4, p4i u k * m4i k v = 16 * m4i u v := by decide
      have hLM4 : L4 * M4 = Matrix.of fun u v => (1 / 16 : ℝ) * (p4i u v : ℝ) := by
        ext u v; simp only [Matrix.mul_apply, hL4z, hM4z, Matrix.of_apply]
        have h := congrArg (fun z : ℤ => (1 / 16 : ℝ) * (z : ℝ)) (hlm_i u v)
        push_cast at h
        rw [← h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by dsimp only [l4i, m4i]; ring
      have hML4 : M4 * L4 = Matrix.of fun u v => (1 / 16 : ℝ) * (p4i u v : ℝ) := by
        ext u v; simp only [Matrix.mul_apply, hL4z, hM4z, Matrix.of_apply]
        have h := congrArg (fun z : ℤ => (1 / 16 : ℝ) * (z : ℝ)) (hml_i u v)
        push_cast at h
        rw [← h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by dsimp only [l4i, m4i]; ring
      refine spectralPinverse_unique (graphLap_isHermitian hC4) ?_ ?_ ?_ ?_
      · ext u v; simp only [Matrix.transpose_apply, M4, Matrix.of_apply, eq_comm]
      · rw [hL4, hLM4, hML4]
      · rw [hL4, hLM4]; ext u v
        simp only [Matrix.mul_apply, hL4z, Matrix.of_apply]
        have h := congrArg (fun z : ℤ => (1 / 16 : ℝ) * (z : ℝ)) (hpl_i u v)
        push_cast at h
        rw [show (1 / 16 : ℝ) * (16 * (l4i u v : ℝ)) = (l4i u v : ℝ) by ring] at h
        rw [← h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by dsimp only [l4i]; ring
      · rw [hL4, hML4]; ext u v
        simp only [Matrix.mul_apply, hM4z, Matrix.of_apply]
        have h := congrArg (fun z : ℤ => (1 / 16 : ℝ) * ((1 / 16 : ℝ) * (z : ℝ))) (hpm_i u v)
        push_cast at h
        rw [show (1 / 16 : ℝ) * ((1 / 16 : ℝ) * (16 * (m4i u v : ℝ))) =
          (1 / 16 : ℝ) * (m4i u v : ℝ) by ring] at h
        rw [← h, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by dsimp only [m4i]; ring
    have hM4_res : ∀ a b : Fin 4, effRes hC4 a b = M4 a a - 2 * M4 a b + M4 b b := by
      intro a b; unfold effRes; rw [← hM4_eq]
      have hba : M4 b a = M4 a b := by simp [M4, eq_comm]
      have hmv : ∀ x, (M4 *ᵥ (fun y => stdBasis a y - stdBasis b y)) x = M4 x a - M4 x b := by
        intro x; simp [Matrix.mulVec, dotProduct, stdBasis, mul_sub]
      calc dotProduct (fun y => stdBasis a y - stdBasis b y)
            (M4 *ᵥ (fun y => stdBasis a y - stdBasis b y))
          = (M4 *ᵥ (fun y => stdBasis a y - stdBasis b y)) a -
            (M4 *ᵥ (fun y => stdBasis a y - stdBasis b y)) b := by
            simp only [dotProduct, stdBasis, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
              zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ = (M4 a a - M4 a b) - (M4 b a - M4 b b) := by rw [hmv a, hmv b]
        _ = M4 a a - 2 * M4 a b + M4 b b := by rw [hba]; ring
    have h01 : effRes hC4 0 1 = 3 / 4 := by
      rw [hM4_res 0 1]; simp [M4]; norm_num
    have h02 : effRes hC4 0 2 = 1 := by
      rw [hM4_res 0 2]; simp [M4]; norm_num
    have hfost4 : (1 / 2 : ℝ) * ∑ u : Fin 4, ∑ v : Fin 4, cycle4Adj u v * effRes hC4 u v = 3 := by
      rw [(effective_resistance_and_foster_theorem cycle4Adj hC4).2.2.2.2.2.2.1, ← hM4_eq, hL4]
      have hLM4_tr : (L4 * M4).trace = 3 := by
        have htr_i : ∑ u : Fin 4, ∑ k : Fin 4,
            (if u = k then (2 : ℤ) else if u.val % 2 = k.val % 2 then 0 else -1) *
            (if k = u then (5 : ℤ) else if k.val % 2 = u.val % 2 then -3 else -1) = 48 := by decide
        have h := congrArg (fun z : ℤ => (1 / 16 : ℝ) * (z : ℝ)) htr_i
        push_cast at h
        rw [show (1 / 16 : ℝ) * (48 : ℝ) = 3 by norm_num] at h
        rw [← h, Matrix.trace, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Matrix.diag_apply, Matrix.mul_apply, L4, M4, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> norm_num <;> ring
      exact hLM4_tr
    have heig4 : quadBilin cycle4Adj ![1, -1, 1, -1] ![1, -1, 1, -1] =
        -2 * normSq ![1, -1, 1, -1] := by
      simp only [quadBilin, normSq, cycle4Adj, Matrix.of_apply, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
    exact ⟨h01, h02, hfost4, heig4⟩
  -- 3. Bipartite K_{3,3} (pure Int decide bridges — 0.01s compile!)
  · have hK33 : IsWeightedGraph k33Adj := by
      refine ⟨?_, ?_, ?_⟩
      · intro u v; simp [k33Adj, iff_comm]
      · intro u; simp [k33Adj]
      · intro u v; simp [k33Adj]; split_ifs <;> norm_num
    let S : Finset (Fin 6) := {0, 1, 2}
    let T : Finset (Fin 6) := {3, 4, 5}
    have hdeg_i : ∀ u : Fin 6, ∑ v : Fin 6,
        (if (u.val < 3) = (v.val < 3) then (0 : ℤ) else 1) = 3 := by decide
    have hreg : IsRegularAdj k33Adj 3 := by
      refine ⟨hK33.1, fun u => ?_⟩
      have h := congrArg (fun k : ℤ => (k : ℝ)) (hdeg_i u)
      simpa [k33Adj] using h
    let L6 : Matrix (Fin 6) (Fin 6) ℝ :=
      Matrix.of fun u v =>
        if u = v then 3 else if (u.val < 3) = (v.val < 3) then 0 else -1
    let M6 : Matrix (Fin 6) (Fin 6) ℝ :=
      Matrix.of fun u v =>
        if u = v then 1 / 4 else if (u.val < 3) = (v.val < 3) then -1 / 12 else -1 / 36
    have hL6 : graphLap k33Adj = L6 := by
      ext u v
      simp only [graphLap, Matrix.sub_apply, Matrix.diagonal_apply, L6, Matrix.of_apply, k33Adj]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte]
        have hd' : (∑ v : Fin 6, if (u.val < 3) = (v.val < 3) then (0 : ℝ) else 1) = 3 := by
          simpa [k33Adj] using hreg.2 u
        rw [hd']; norm_num
      · simp only [huv, ↓reduceIte]
        by_cases hp : (u.val < 3) = (v.val < 3) <;> simp [hp]
    let l6i : Fin 6 → Fin 6 → ℤ := fun u v =>
      if u = v then 3 else if (u.val < 3) = (v.val < 3) then 0 else -1
    let m6i : Fin 6 → Fin 6 → ℤ := fun u v =>
      if u = v then 9 else if (u.val < 3) = (v.val < 3) then -3 else -1
    let p6i : Fin 6 → Fin 6 → ℤ := fun u v => if u = v then 30 else -6
    have hlm6_i : ∀ u v : Fin 6, ∑ k : Fin 6, l6i u k * m6i k v = p6i u v := by decide
    have hml6_i : ∀ u v : Fin 6, ∑ k : Fin 6, m6i u k * l6i k v = p6i u v := by decide
    have hpl6_i : ∀ u v : Fin 6, ∑ k : Fin 6, p6i u k * l6i k v = 36 * l6i u v := by decide
    have hpm6_i : ∀ u v : Fin 6, ∑ k : Fin 6, p6i u k * m6i k v = 36 * m6i u v := by decide
    have hL6z : ∀ u v : Fin 6, L6 u v = (l6i u v : ℝ) := by
      intro u v; simp only [L6, Matrix.of_apply, l6i]; split_ifs <;> norm_num
    have hM6z : ∀ u v : Fin 6, M6 u v = (1 / 36 : ℝ) * (m6i u v : ℝ) := by
      intro u v; simp only [M6, Matrix.of_apply, m6i]; split_ifs <;> norm_num
    have hLM6 : L6 * M6 = Matrix.of fun u v => (1 / 36 : ℝ) * (p6i u v : ℝ) := by
      ext u v; simp only [Matrix.mul_apply, hL6z, hM6z, Matrix.of_apply]
      have h := congrArg (fun z : ℤ => (1 / 36 : ℝ) * (z : ℝ)) (hlm6_i u v)
      push_cast at h
      rw [← h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hML6 : M6 * L6 = Matrix.of fun u v => (1 / 36 : ℝ) * (p6i u v : ℝ) := by
      ext u v; simp only [Matrix.mul_apply, hL6z, hM6z, Matrix.of_apply]
      have h := congrArg (fun z : ℤ => (1 / 36 : ℝ) * (z : ℝ)) (hml6_i u v)
      push_cast at h
      rw [← h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hM6_eq : M6 = spectralPinverse (graphLap_isHermitian hK33) := by
      refine spectralPinverse_unique (graphLap_isHermitian hK33) ?_ ?_ ?_ ?_
      · ext u v; simp [M6, eq_comm, iff_comm]
      · rw [hL6, hLM6, hML6]
      · rw [hL6, hLM6]; ext u v
        simp only [Matrix.mul_apply, hL6z, Matrix.of_apply]
        have h := congrArg (fun z : ℤ => (1 / 36 : ℝ) * (z : ℝ)) (hpl6_i u v)
        push_cast at h
        rw [show (1 / 36 : ℝ) * (36 * (l6i u v : ℝ)) = (l6i u v : ℝ) by ring] at h
        rw [← h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      · rw [hL6, hML6]; ext u v
        simp only [Matrix.mul_apply, hM6z, Matrix.of_apply]
        have h := congrArg (fun z : ℤ => (1 / 36 : ℝ) * ((1 / 36 : ℝ) * (z : ℝ))) (hpm6_i u v)
        push_cast at h
        rw [show (1 / 36 : ℝ) * ((1 / 36 : ℝ) * (36 * (m6i u v : ℝ))) =
          (1 / 36 : ℝ) * (m6i u v : ℝ) by ring] at h
        rw [← h, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    have h03 : effRes hK33 0 3 = 5 / 9 := by
      unfold effRes; rw [← hM6_eq]
      have hvu : M6 3 0 = M6 0 3 := by simp [M6, eq_comm, iff_comm]
      have hmv : ∀ a, (M6 *ᵥ (fun x => stdBasis 0 x - stdBasis 3 x)) a = M6 a 0 - M6 a 3 := by
        intro a; simp [Matrix.mulVec, dotProduct, stdBasis, mul_sub]
      calc dotProduct (fun x => stdBasis 0 x - stdBasis 3 x)
            (M6 *ᵥ (fun x => stdBasis 0 x - stdBasis 3 x))
          = (M6 *ᵥ (fun x => stdBasis 0 x - stdBasis 3 x)) 0 -
            (M6 *ᵥ (fun x => stdBasis 0 x - stdBasis 3 x)) 3 := by
            simp only [dotProduct, stdBasis, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
              zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ = (M6 0 0 - M6 0 3) - (M6 3 0 - M6 3 3) := by rw [hmv 0, hmv 3]
        _ = 5 / 9 := by rw [hvu]; simp [M6]; norm_num
    have hfost6 : (1 / 2 : ℝ) * ∑ u : Fin 6, ∑ v : Fin 6, k33Adj u v * effRes hK33 u v = 5 := by
      rw [(effective_resistance_and_foster_theorem k33Adj hK33).2.2.2.2.2.2.1, ← hM6_eq, hL6, hLM6]
      simp [Matrix.trace, Matrix.diag_apply, p6i]; norm_num
    have hlam2 : ∀ z : Fin 6 → ℝ, ∑ u, z u = 0 → quadBilin k33Adj z z ≤ 0 * normSq z := by
      intro z hz
      have hq : quadBilin k33Adj z z = 2 * (z 0 + z 1 + z 2) * (z 3 + z 4 + z 5) := by
        simp [quadBilin, k33Adj, Fin.sum_univ_six]; ring
      have hsum : z 0 + z 1 + z 2 + (z 3 + z 4 + z 5) = 0 := by
        have := hz; simp [Fin.sum_univ_six] at this; linarith
      have hb : z 3 + z 4 + z 5 = -(z 0 + z 1 + z 2) := by linarith
      rw [hq, zero_mul, hb]; nlinarith [sq_nonneg (z 0 + z 1 + z 2)]
    have hS_card : S.card = 3 := by decide
    have hT_card : T.card = 3 := by decide
    have heST : edgeWeight k33Adj S T = 9 := by
      simp [edgeWeight, S, T, k33Adj]
      norm_num
    have hsqrt : Real.sqrt ((3 : ℝ) * 3 * (1 - 3 / 6) * (1 - 3 / 6)) = 3 / 2 := by
      rw [show (3 : ℝ) * 3 * (1 - 3 / 6) * (1 - 3 / 6) = (3 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    refine ⟨hreg, h03, hfost6, ?_, hlam2, ?_, ?_⟩
    · rw [heST, hS_card, hT_card]; norm_num
    · rw [hS_card, hT_card]; norm_num [hsqrt]
    · rw [heST, hS_card, hT_card]; norm_num

end TheoryLab.NNSubRiemannian.A47
