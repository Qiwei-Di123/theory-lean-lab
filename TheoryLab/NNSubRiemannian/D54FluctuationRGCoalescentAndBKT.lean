import Mathlib

/-!
# D54 (`D-18` | NEW Level-2 Frontier: Fluctuation Theorems & TUR, 1D/2D Ising & Wilson–Fisher RG, Fekete/Renewal/Kingman Coalescent & BKT / Lotka–Volterra Competition)

Opens brand-new Level-2 frontier **`D-18`** (**241st Lean file**), uniting four landmark pillars
of non-equilibrium statistical mechanics, renormalization group theory, stochastic processes, and
nonlinear population/topological dynamics:

1. **Thermodynamic Fluctuation Theorems, Jarzynski Equality, Schnakenberg H-Theorem & TUR
   (`fluctuation_jarzynski_schnakenberg_and_tur`)**:
   - **Crooks Fluctuation Theorem** on any finite path space `Ω` with involution `rev`:
     `∑_{σ_F = s} pF ω = exp s * ∑_{σ_R = -s} pR ω` (and steady-state Gallavotti–Cohen
     `pF = pR`), **Integral Fluctuation Theorem** `𝔼[e^{-σ_F}] = 1`, and **2nd Law**
     `0 ≤ 𝔼[σ_F]` with equality **iff** microscopic reversibility `pF ω = pR (rev ω)`.
   - **Full Path-Space Jarzynski Equality** (arbitrary finite `S`, arbitrary `K`-step protocol
     `x : Fin (K + 1) → S`, Markov transitions `T_k` preserving `π_k ∝ e^{-β E_k}`):
     `𝔼[e^{-β W}] = Z_K / Z_0 = e^{-β (F_K - F_0)}` and **Work Dissipation** `F_K - F_0 ≤ 𝔼[W]`.
   - **Schnakenberg Entropy Production & CTMC H-Theorem**: `σ̇ ≥ 0` with `σ̇ = 0 ↔` detailed balance,
     and exact `HasDerivAt` free-energy dissipation `d/dt KL(p_t ‖ π) = -σ̇(p_t) ≤ 0`.
   - **Barato–Seifert Thermodynamic Uncertainty Relation (TUR)** on any `N`-state unicyclic ring:
     universal sharp inequality `2 (t - 1)² ≤ (t² - 1) log t` for all `t > 0` (strict for `t ≠ 1`),
     yielding `N`-independent `σ̇ · (2 D) / J² > 2` for `k₊ ≠ k₋`.

2. **1D Ising Transfer Matrix & Decimation RG, 2D Kramers–Wannier Self-Duality & Wilson–Fisher `ε`-Expansion
   (`ising_rg_kramers_wannier_and_wilson_fisher`)**:
   - Exact `2 × 2` 1D Ising transfer matrix eigenvalues `λ±`, trace/det, periodic partition function
     `tr(T^N) = λ₊^N + λ₋^N` for ALL `N : ℕ` (via Cayley–Hamilton recurrence!), zero-field correlation
     length `ξ(K) = -1 / log (tanh K)` (`(1/4) e^{2K} ≤ ξ(K) ≤ (1/2) e^{2K}` for `e^{-2K} ≤ 1/2`,
     `ξ(K) → +∞`), and exact decimation RG `(isingT K 0)² = (2 √(cosh 2K)) • isingT K' 0`
     (`tanh K' = tanh² K`) proving `K^[t] → 0` for ALL `K ≥ 0` (no finite-`T` transition in 1D!).
   - Exact 2D Ising **Kramers–Wannier self-duality** involution `sinh(2 K) sinh(2 K*) = 1` with
     unique positive fixed point `K_c = ½ log(1 + √2)`.
   - **Wilson–Fisher `φ⁴` 1-loop RG ODE** `u' = ε u - b u²` (`b > 0`): exact closed-form 3-regime
     solution (`ε < 0` Gaussian stable, `ε = 0` `Θ(1/t)` marginal decay, `ε > 0` transcritical
     bifurcation to stable fixed point `u* = ε / b` with eigenvalue `-ε < 0`).

3. **Fekete's Subadditive Lemma, Renewal Inspection Paradox & Kingman's `n`-Coalescent
   (`fekete_renewal_and_kingman_coalescent`)**:
   - **Fekete's Subadditive Lemma**: any bounded-below-in-average subadditive sequence satisfies
     `a_n / n → inf_{m ≥ 1} a_m / m`.
   - **Renewal Inspection Paradox**: length-biased distribution gives
     `𝔼_bias[T] = 𝔼[T²] / 𝔼[T] = μ + Var(T) / μ ≥ μ` (equality iff a.s. constant) and uniform
     residual age `𝔼[R] = 𝔼[T²] / (2 μ)`; discrete geometric renewal count `𝔼[N_t] = t p`.
   - **Kingman's `n`-Coalescent**: exact telescoping `𝔼[T_MRCA(n)] = 2(1 - 1/n) → 2`, uniform
     variance bound `Var(T_MRCA(n)) ≤ 4/3`, and logarithmic total branch length `2 H_{n-1}`.

4. **Kosterlitz–Thouless (BKT) Hyperbolic RG Flow & 2-Species Lotka–Volterra Competition
   (`bkt_rg_and_lotka_volterra_competition`)**:
   - Complete exact 3-regime analytic solution of the BKT marginal RG equations
     `x' = -A y², y' = -x y` (`A > 0`): conserved hyperbolic invariant `x² - A y² = const`,
     superfluid fixed-line flow (`y → 0, x → a > 0`), marginal separatrix (`Θ(1/ℓ)` to `(0, 0)`),
     and vortex-plasma finite-scale blowup (`x² - A y² = -b² < 0`).
   - Complete 4-regime 2-species **Lotka–Volterra competition** phase diagram: exact Jacobian
     trace/det at all 4 equilibria, **global Goh–Volterra Lyapunov stability** of coexistence
     (`α < 1 ∧ β < 1`), saddle bistability (`α > 1 ∧ β > 1`), and **unconditional global
     competitive exclusion** (`α < 1 ∧ β > 1`, covering both `α β ≤ 1` and `α β > 1`!).

5. **Concrete Witnesses (`ness_rg_coalescent_bkt_d54_witness`)**.
-/

namespace TheoryLab.NNSubRiemannian.D54

open scoped BigOperators
open Filter Topology

/-! ## Section 1: Fluctuation Theorems, Jarzynski Equality, Schnakenberg H-Theorem & TUR -/

/-- Path-space entropy production `σ(ω) = log(pF(ω) / pR(rev ω))`. -/
noncomputable def pathEP {Ω : Type*} (rev : Ω → Ω) (pF pR : Ω → ℝ) (ω : Ω) : ℝ :=
  Real.log (pF ω / pR (rev ω))

/-- Discrete protocol full-path probability on `Fin (K + 1) → S`. -/
noncomputable def protocolPathProb {S : Type*} [Fintype S]
    (π0 : S → ℝ) (T : ℕ → S → S → ℝ) : ∀ {K : ℕ}, (Fin (K + 1) → S) → ℝ
  | 0, x => π0 (x 0)
  | K + 1, x => protocolPathProb π0 T (Fin.init x) *
      T (K + 1) (Fin.init x (Fin.last K)) (x (Fin.last (K + 1)))

/-- Discrete protocol cumulative work `∑_{k=0}^{K-1} (E_{k+1}(x_k) - E_k(x_k))`. -/
def protocolWork {S : Type*} (E : ℕ → S → ℝ) : ∀ {K : ℕ}, (Fin (K + 1) → S) → ℝ
  | 0, _ => 0
  | K + 1, x => protocolWork E (Fin.init x) +
      (E (K + 1) (Fin.init x (Fin.last K)) - E K (Fin.init x (Fin.last K)))

/-- Partition function `Z_k = ∑_x exp(-β E_k(x))`. -/
noncomputable def boltzZ {S : Type*} [Fintype S] (β : ℝ) (E : ℕ → S → ℝ) (k : ℕ) : ℝ :=
  ∑ x : S, Real.exp (-β * E k x)

/-- Schnakenberg entropy production rate `(1/2) ∑_{i, j} (J_{ij} - J_{ji}) log(J_{ij} / J_{ji})`. -/
noncomputable def schnakenbergEP {S : Type*} [Fintype S] (Q : S → S → ℝ) (p : S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : S, ∑ j : S,
    (p i * Q i j - p j * Q j i) * Real.log ((p i * Q i j) / (p j * Q j i))

private lemma flux_log_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsupp : 0 < a ↔ 0 < b) :
    0 ≤ (a - b) * Real.log (a / b) := by
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by
      by_contra h
      have := hsupp.mpr (lt_of_le_of_ne hb (Ne.symm h))
      linarith
    simp [ha0, hb0]
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hbp : 0 < b := hsupp.mp hap
    rcases le_or_gt b a with hba | hab
    · exact mul_nonneg (sub_nonneg.mpr hba) (Real.log_nonneg ((one_le_div hbp).mpr hba))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab.le)
        (Real.log_nonpos (div_nonneg hap.le hbp.le) ((div_le_one hbp).mpr hab.le))

private lemma flux_log_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsupp : 0 < a ↔ 0 < b) :
    (a - b) * Real.log (a / b) = 0 ↔ a = b := by
  constructor
  · intro h
    by_cases ha0 : a = 0
    · have hb0 : b = 0 := by
        by_contra hbne
        have := hsupp.mpr (lt_of_le_of_ne hb (Ne.symm hbne))
        linarith
      rw [ha0, hb0]
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hbp : 0 < b := hsupp.mp hap
      rcases mul_eq_zero.mp h with hsub | hlog
      · linarith
      · have h1 : a / b = 1 := by
          have := congrArg Real.exp hlog
          rwa [Real.exp_log (div_pos hap hbp), Real.exp_zero] at this
        exact (div_eq_one_iff_eq hbp.ne').mp h1
  · rintro rfl; simp

/-- **Sharp TUR elementary inequality**: `2 (t - 1)² ≤ (t² - 1) log t` for ALL `t > 0`,
with strict inequality for `t ≠ 1`. -/
lemma tur_elem_ineq {t : ℝ} (ht : 0 < t) :
    2 * (t - 1) ^ 2 ≤ (t ^ 2 - 1) * Real.log t ∧
    (t ≠ 1 → 2 * (t - 1) ^ 2 < (t ^ 2 - 1) * Real.log t) := by
  let g : ℝ → ℝ := fun x => (x + 1) * Real.log x - 2 * (x - 1)
  have hg_deriv : ∀ x > 0, HasDerivAt g (Real.log x + x⁻¹ - 1) x := fun x hx => by
    have h1 : HasDerivAt (fun s => s + 1) 1 x := (hasDerivAt_id x).add_const 1
    have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
    have h3 : HasDerivAt (fun s => 2 * (s - 1)) 2 x := by
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul (2 : ℝ)
    convert (h1.mul h2).sub h3 using 1
    field_simp [hx.ne']
    ring
  have hgp_pos : ∀ x > 0, x ≠ 1 → 0 < Real.log x + x⁻¹ - 1 := fun x hx hx1 => by
    have hinv_ne : x⁻¹ ≠ 1 := fun h => hx1 (by field_simp [hx.ne'] at h; linarith)
    have hlt := Real.add_one_lt_exp (show x⁻¹ - 1 ≠ 0 by intro h; exact hinv_ne (by linarith))
    have hlog_lt : Real.log x⁻¹ < x⁻¹ - 1 := by
      calc Real.log x⁻¹ < Real.log (Real.exp (x⁻¹ - 1)) :=
            Real.log_lt_log (inv_pos.mpr hx) (by linarith)
        _ = x⁻¹ - 1 := Real.log_exp _
    rw [Real.log_inv] at hlog_lt
    linarith
  have hcont : ∀ a b : ℝ, 0 < a → ContinuousOn g (Set.Icc a b) := fun a b ha =>
    ((continuousOn_id.add continuousOn_const).mul
      (Real.continuousOn_log.mono fun s hs => (show (0 : ℝ) < s by linarith [hs.1]).ne')).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hgt1 : ∀ x, 1 < x → 0 < g x := fun x hx => by
    have hmono : StrictMonoOn g (Set.Icc 1 x) :=
      strictMonoOn_of_deriv_pos (convex_Icc 1 x) (hcont 1 x one_pos) fun s hs => by
        rw [interior_Icc] at hs
        rw [(hg_deriv s (by linarith [hs.1])).deriv]
        exact hgp_pos s (by linarith [hs.1]) (by linarith [hs.1])
    have := hmono ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx
    simpa [g] using this
  have hlt1 : ∀ x, 0 < x → x < 1 → g x < 0 := fun x hx hx1 => by
    have hmono : StrictMonoOn g (Set.Icc x 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc x 1) (hcont x 1 hx) fun s hs => by
        rw [interior_Icc] at hs
        rw [(hg_deriv s (by linarith [hs.1])).deriv]
        exact hgp_pos s (by linarith [hs.1]) (by linarith [hs.2])
    have := hmono ⟨le_rfl, hx1.le⟩ ⟨hx1.le, le_rfl⟩ hx1
    simpa [g] using this
  have hfac : (t ^ 2 - 1) * Real.log t - 2 * (t - 1) ^ 2 = (t - 1) * g t := by
    dsimp only [g]; ring
  have hstrict : t ≠ 1 → 0 < (t - 1) * g t := fun hne => by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mul_pos_of_neg_of_neg (by linarith) (hlt1 t ht hlt)
    · exact mul_pos (by linarith) (hgt1 t hgt)
  constructor
  · by_cases h1 : t = 1
    · subst h1; simp
    · linarith [hstrict h1]
  · intro h1; linarith [hstrict h1]

private lemma jarzynski_end_mass {S : Type*} [Fintype S] [DecidableEq S]
    (β : ℝ) (E : ℕ → S → ℝ) (T : ℕ → S → S → ℝ)
    (hbal : ∀ k y, ∑ x : S, (Real.exp (-β * E k x) / boltzZ β E k) * T k x y =
      Real.exp (-β * E k y) / boltzZ β E k)
    (K : ℕ) (z : S) :
    ∑ x : Fin (K + 1) → S,
      (if x (Fin.last K) = z then
        protocolPathProb (fun s => Real.exp (-β * E 0 s) / boltzZ β E 0) T x *
          Real.exp (-β * protocolWork E x)
      else 0) =
    Real.exp (-β * E K z) / boltzZ β E 0 := by
  induction K generalizing z with
  | zero =>
    let e : (Fin 1 → S) ≃ S := Equiv.funUnique (Fin 1) S
    rw [← Equiv.sum_comp e.symm]
    simp [e, protocolPathProb, protocolWork]
  | succ k ih =>
    let e : ((Fin (k + 1) → S) × S) ≃ (Fin (k + 2) → S) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun x => (Fin.init x, x (Fin.last (k + 1)))
        left_inv := fun ⟨x', y⟩ => by
          ext i
          · simp [Fin.init_snoc]
          · simp [Fin.snoc_last]
        right_inv := fun x => Fin.snoc_init_self x }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm : ∀ x' : Fin (k + 1) → S,
        ∑ y : S,
          (if (e (x', y)) (Fin.last (k + 1)) = z then
            protocolPathProb (fun s => Real.exp (-β * E 0 s) / boltzZ β E 0) T (e (x', y)) *
              Real.exp (-β * protocolWork E (e (x', y)))
          else 0) =
        (protocolPathProb (fun s => Real.exp (-β * E 0 s) / boltzZ β E 0) T x' *
          Real.exp (-β * protocolWork E x')) *
        Real.exp (-β * (E (k + 1) (x' (Fin.last k)) - E k (x' (Fin.last k)))) *
        T (k + 1) (x' (Fin.last k)) z := fun x' => by
      rw [Finset.sum_eq_single z]
      · simp only [e, Equiv.coe_fn_mk, Fin.snoc_last, if_true, protocolPathProb, protocolWork,
          Fin.init_snoc, mul_add, Real.exp_add]
        ring
      · intro y _ hy; simp [e, Fin.snoc_last, hy]
      · simp
    simp_rw [hterm]
    have hpart : ∀ x' : Fin (k + 1) → S,
        (protocolPathProb (fun s => Real.exp (-β * E 0 s) / boltzZ β E 0) T x' *
          Real.exp (-β * protocolWork E x')) *
        Real.exp (-β * (E (k + 1) (x' (Fin.last k)) - E k (x' (Fin.last k)))) *
        T (k + 1) (x' (Fin.last k)) z =
        ∑ w : S, (if x' (Fin.last k) = w then
          protocolPathProb (fun s => Real.exp (-β * E 0 s) / boltzZ β E 0) T x' *
            Real.exp (-β * protocolWork E x') else 0) *
          (Real.exp (-β * (E (k + 1) w - E k w)) * T (k + 1) w z) := fun x' => by
      rw [Finset.sum_eq_single (x' (Fin.last k))]
      · simp only [if_true]; ring
      · intro w _ hw; simp [Ne.symm hw]
      · simp
    simp_rw [hpart]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ih]
    have hZk : 0 < boltzZ β E (k + 1) :=
      Finset.sum_pos (fun s _ => Real.exp_pos _) ⟨z, Finset.mem_univ z⟩
    have hZ0 : boltzZ β E 0 ≠ 0 :=
      (Finset.sum_pos (fun s _ => Real.exp_pos _) ⟨z, Finset.mem_univ z⟩).ne'
    have hstep : ∑ w : S, Real.exp (-β * E k w) / boltzZ β E 0 *
        (Real.exp (-β * (E (k + 1) w - E k w)) * T (k + 1) w z) =
        (boltzZ β E (k + 1) / boltzZ β E 0) *
        ∑ w : S, (Real.exp (-β * E (k + 1) w) / boltzZ β E (k + 1)) * T (k + 1) w z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hexp : Real.exp (-β * E k w) * Real.exp (-β * (E (k + 1) w - E k w)) =
          Real.exp (-β * E (k + 1) w) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-β * E k w) / boltzZ β E 0 *
            (Real.exp (-β * (E (k + 1) w - E k w)) * T (k + 1) w z)
          = (Real.exp (-β * E k w) * Real.exp (-β * (E (k + 1) w - E k w))) /
              boltzZ β E 0 * T (k + 1) w z := by ring
        _ = Real.exp (-β * E (k + 1) w) / boltzZ β E 0 * T (k + 1) w z := by rw [hexp]
        _ = boltzZ β E (k + 1) / boltzZ β E 0 *
            (Real.exp (-β * E (k + 1) w) / boltzZ β E (k + 1) * T (k + 1) w z) := by
              field_simp [hZk.ne', hZ0]
    rw [hstep, hbal (k + 1) z]
    field_simp [hZk.ne', hZ0]

private lemma protocolPathProb_sum_one {S : Type*} [Fintype S]
    (π0 : S → ℝ) (T : ℕ → S → S → ℝ)
    (hπ : ∑ s : S, π0 s = 1) (hT : ∀ k x, ∑ y : S, T k x y = 1) :
    ∀ K : ℕ, ∑ x : Fin (K + 1) → S, protocolPathProb π0 T x = 1
  | 0 => by
    let e : (Fin 1 → S) ≃ S := Equiv.funUnique (Fin 1) S
    rw [← Equiv.sum_comp e.symm]
    simpa [protocolPathProb, e] using hπ
  | k + 1 => by
    let e : ((Fin (k + 1) → S) × S) ≃ (Fin (k + 2) → S) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun x => (Fin.init x, x (Fin.last (k + 1)))
        left_inv := fun ⟨x', y⟩ => by
          ext i
          · simp [Fin.init_snoc]
          · simp [Fin.snoc_last]
        right_inv := fun x => Fin.snoc_init_self x }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ x' : Fin (k + 1) → S,
        ∑ y : S, protocolPathProb π0 T (e (x', y)) = protocolPathProb π0 T x' := fun x' => by
      simp only [e, Equiv.coe_fn_mk, protocolPathProb, Fin.init_snoc, Fin.snoc_last,
        ← Finset.mul_sum, hT, mul_one]
    simp_rw [hinner]
    exact protocolPathProb_sum_one π0 T hπ hT k

private lemma protocolPathProb_nonneg {S : Type*} [Fintype S]
    (π0 : S → ℝ) (T : ℕ → S → S → ℝ)
    (hπ : ∀ s, 0 ≤ π0 s) (hT : ∀ k x y, 0 ≤ T k x y) :
    ∀ {K : ℕ} (x : Fin (K + 1) → S), 0 ≤ protocolPathProb π0 T x
  | 0, x => hπ (x 0)
  | _ + 1, x => mul_nonneg (protocolPathProb_nonneg π0 T hπ hT (Fin.init x)) (hT _ _ _)

/-- **Master Theorem 1 (`D54`)**: Crooks Fluctuation Theorem, Steady-State Gallavotti–Cohen,
Integral Fluctuation Theorem, Full Path-Space Jarzynski Equality, Schnakenberg Entropy Production
& CTMC H-Theorem, and the Barato–Seifert Thermodynamic Uncertainty Relation (TUR). -/
theorem fluctuation_jarzynski_schnakenberg_and_tur.{u, v}
    {Ω : Type u} [Fintype Ω] [DecidableEq Ω]
    {S : Type v} [Fintype S] [DecidableEq S] :
    -- (1) Crooks Fluctuation Theorem (forward `σ_F` vs reverse `σ_R`), IFT, and 2nd Law
    (∀ (rev : Ω → Ω) (pF pR : Ω → ℝ),
      (∀ ω, rev (rev ω) = ω) →
      (∀ ω, 0 < pF ω) → (∀ ω, 0 < pR ω) →
      ∑ ω, pF ω = 1 → ∑ ω, pR ω = 1 →
      (∀ ω, pF ω = pR (rev ω) * Real.exp (pathEP rev pF pR ω)) ∧
      (∀ s : ℝ,
        ∑ ω ∈ Finset.univ.filter (fun ω => pathEP rev pF pR ω = s), pF ω =
        Real.exp s * ∑ ω ∈ Finset.univ.filter (fun ω => pathEP rev pR pF ω = -s), pR ω) ∧
      (∑ ω, pF ω * Real.exp (-pathEP rev pF pR ω) = 1) ∧
      (0 ≤ ∑ ω, pF ω * pathEP rev pF pR ω) ∧
      ((∑ ω, pF ω * pathEP rev pF pR ω = 0) ↔ ∀ ω, pF ω = pR (rev ω))) ∧
    -- (2) Full path-space Jarzynski Equality & Work Dissipation Inequality (all `K : ℕ`)
    (∀ (β : ℝ) (E : ℕ → S → ℝ) (T : ℕ → S → S → ℝ) (K : ℕ),
      0 < β → Nonempty S →
      (∀ k x y, 0 ≤ T k x y) → (∀ k x, ∑ y : S, T k x y = 1) →
      (∀ k y, ∑ x : S, (Real.exp (-β * E k x) / boltzZ β E k) * T k x y =
        Real.exp (-β * E k y) / boltzZ β E k) →
      let π0 := fun s => Real.exp (-β * E 0 s) / boltzZ β E 0
      let ΔF := -(1 / β) * Real.log (boltzZ β E K) - (-(1 / β) * Real.log (boltzZ β E 0))
      (∑ x : Fin (K + 1) → S, protocolPathProb π0 T x * Real.exp (-β * protocolWork E x) =
        boltzZ β E K / boltzZ β E 0) ∧
      (boltzZ β E K / boltzZ β E 0 = Real.exp (-β * ΔF)) ∧
      (ΔF ≤ ∑ x : Fin (K + 1) → S, protocolPathProb π0 T x * protocolWork E x)) ∧
    -- (3) Schnakenberg Entropy Production & CTMC Free-Energy H-Theorem
    (∀ (Q : S → S → ℝ) (π : S → ℝ) (p : ℝ → S → ℝ) (t : ℝ),
      (∀ i j, 0 ≤ Q i j) → (∀ i j, 0 < Q i j ↔ 0 < Q j i) →
      (∀ i, 0 < π i) → (∀ i j, π i * Q i j = π j * Q j i) →
      (∀ i, 0 < p t i) →
      (∀ i, HasDerivAt (fun s => p s i)
        (∑ j : S, (p t j * Q j i - p t i * Q i j)) t) →
      0 ≤ schnakenbergEP Q (p t) ∧
      (schnakenbergEP Q (p t) = 0 ↔ ∀ i j, p t i * Q i j = p t j * Q j i) ∧
      HasDerivAt (fun s => ∑ i : S, p s i * Real.log (p s i / π i))
        (-schnakenbergEP Q (p t)) t) ∧
    -- (4) Barato–Seifert TUR on any `N`-state unicyclic ring (`N ≥ 1`)
    (∀ (N : ℕ) (kPos kNeg : ℝ), 1 ≤ N → 0 < kPos → 0 < kNeg → kPos ≠ kNeg →
      let J := (kPos - kNeg) / (N : ℝ)
      let D := (kPos + kNeg) / (2 * (N : ℝ) ^ 2)
      let σdot := (kPos - kNeg) * Real.log (kPos / kNeg)
      0 < σdot ∧ 2 < σdot * (2 * D) / J ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Crooks, IFT, 2nd Law
    intro rev pF pR hinv hpF hpR hsumF hsumR
    let eRev : Ω ≃ Ω := ⟨rev, rev, hinv, hinv⟩
    have hratio : ∀ ω, pF ω = pR (rev ω) * Real.exp (pathEP rev pF pR ω) := fun ω => by
      rw [pathEP, Real.exp_log (div_pos (hpF ω) (hpR (rev ω)))]
      field_simp [(hpR (rev ω)).ne']
    have hcrooks : ∀ s : ℝ,
        ∑ ω ∈ Finset.univ.filter (fun ω => pathEP rev pF pR ω = s), pF ω =
        Real.exp s * ∑ ω ∈ Finset.univ.filter (fun ω => pathEP rev pR pF ω = -s), pR ω := fun s => by
      rw [Finset.mul_sum]
      calc ∑ ω ∈ Finset.univ.filter (fun ω => pathEP rev pF pR ω = s), pF ω
          = ∑ ω ∈ Finset.univ.filter (fun ω => pathEP rev pF pR ω = s),
              Real.exp s * pR (rev ω) :=
            Finset.sum_congr rfl fun ω hω => by
              have hs : pathEP rev pF pR ω = s := (Finset.mem_filter.mp hω).2
              rw [hratio ω, hs, mul_comm]
        _ = ∑ ω ∈ Finset.univ.filter (fun ω => pathEP rev pR pF ω = -s),
              Real.exp s * pR ω := by
            refine Finset.sum_bij (fun ω _ => rev ω) ?_ ?_ ?_ ?_
            · intro ω hω
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
              rw [pathEP, hinv, ← hω, pathEP, ← Real.log_inv, inv_div]
            · intro a _ b _ h; simpa [hinv] using congrArg rev h
            · intro b hb
              refine ⟨rev b, ?_, hinv b⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              rw [pathEP, hinv]
              have h1 : Real.log (pF (rev b) / pR b) = -Real.log (pR b / pF (rev b)) := by
                rw [← Real.log_inv, inv_div]
              rw [h1, show Real.log (pR b / pF (rev b)) = pathEP rev pR pF b from rfl, hb, neg_neg]
            · intro _ _; rfl
    have hift : ∑ ω, pF ω * Real.exp (-pathEP rev pF pR ω) = 1 := by
      have hterm : ∀ ω, pF ω * Real.exp (-pathEP rev pF pR ω) = pR (rev ω) := fun ω => by
        rw [Real.exp_neg, pathEP, Real.exp_log (div_pos (hpF ω) (hpR (rev ω)))]
        field_simp [(hpF ω).ne', (hpR (rev ω)).ne']
      simp_rw [hterm]
      rw [show (∑ ω : Ω, pR (rev ω)) = ∑ ω : Ω, pR (eRev ω) from rfl, Equiv.sum_comp eRev]
      exact hsumR
    have hpt_nn : ∀ ω, 0 ≤ pF ω * (Real.exp (-pathEP rev pF pR ω) - (1 - pathEP rev pF pR ω)) :=
      fun ω => mul_nonneg (hpF ω).le (by linarith [Real.add_one_le_exp (-pathEP rev pF pR ω)])
    have hgap : ∑ ω, pF ω * (Real.exp (-pathEP rev pF pR ω) - (1 - pathEP rev pF pR ω)) =
        ∑ ω, pF ω * pathEP rev pF pR ω := by
      have heq : ∀ ω, pF ω * (Real.exp (-pathEP rev pF pR ω) - (1 - pathEP rev pF pR ω)) =
          pF ω * Real.exp (-pathEP rev pF pR ω) - pF ω + pF ω * pathEP rev pF pR ω := fun ω => by ring
      simp_rw [heq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hift, hsumF]
      ring
    have h2nd : 0 ≤ ∑ ω, pF ω * pathEP rev pF pR ω := by
      rw [← hgap]; exact Finset.sum_nonneg fun ω _ => hpt_nn ω
    have heq_iff : (∑ ω, pF ω * pathEP rev pF pR ω = 0) ↔ ∀ ω, pF ω = pR (rev ω) := by
      constructor
      · intro h0 ω
        rw [← hgap] at h0
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hpt_nn w)).mp h0 ω
          (Finset.mem_univ ω)
        have hdiff0 : Real.exp (-pathEP rev pF pR ω) - (1 - pathEP rev pF pR ω) = 0 :=
          (mul_eq_zero.mp hterm0).resolve_left (hpF ω).ne'
        have hσ0 : pathEP rev pF pR ω = 0 := by
          by_contra hne
          linarith [hdiff0, Real.add_one_lt_exp (show -pathEP rev pF pR ω ≠ 0 by intro h; exact hne (by linarith))]
        have := hratio ω
        rwa [hσ0, Real.exp_zero, mul_one] at this
      · intro hall
        refine Finset.sum_eq_zero fun ω _ => ?_
        rw [pathEP, hall ω, div_self (hpR (rev ω)).ne', Real.log_one, mul_zero]
    exact ⟨hratio, hcrooks, hift, h2nd, heq_iff⟩
  · -- (2) Full path-space Jarzynski Equality
    intro β E T K hβ hne hTnn hTsum hbal π0 ΔF
    have hZ0 : 0 < boltzZ β E 0 := Finset.sum_pos (fun _ _ => Real.exp_pos _) (Finset.univ_nonempty_iff.mpr hne)
    have hZK : 0 < boltzZ β E K := Finset.sum_pos (fun _ _ => Real.exp_pos _) (Finset.univ_nonempty_iff.mpr hne)
    have hjarz : ∑ x : Fin (K + 1) → S, protocolPathProb π0 T x * Real.exp (-β * protocolWork E x) =
        boltzZ β E K / boltzZ β E 0 := by
      calc ∑ x : Fin (K + 1) → S, protocolPathProb π0 T x * Real.exp (-β * protocolWork E x)
          = ∑ x : Fin (K + 1) → S, ∑ z : S,
              (if x (Fin.last K) = z then
                protocolPathProb π0 T x * Real.exp (-β * protocolWork E x) else 0) :=
            Finset.sum_congr rfl fun x _ => by simp
        _ = ∑ z : S, ∑ x : Fin (K + 1) → S,
              (if x (Fin.last K) = z then
                protocolPathProb π0 T x * Real.exp (-β * protocolWork E x) else 0) := Finset.sum_comm
        _ = ∑ z : S, Real.exp (-β * E K z) / boltzZ β E 0 :=
            Finset.sum_congr rfl fun z _ => jarzynski_end_mass β E T hbal K z
        _ = boltzZ β E K / boltzZ β E 0 := by rw [← Finset.sum_div]; rfl
    have hΔF_eq : boltzZ β E K / boltzZ β E 0 = Real.exp (-β * ΔF) := by
      have : -β * ΔF = Real.log (boltzZ β E K) - Real.log (boltzZ β E 0) := by
        dsimp only [ΔF]; field_simp [hβ.ne']; ring
      rw [this, Real.exp_sub, Real.exp_log hZK, Real.exp_log hZ0]
    have hπsum : ∑ s : S, π0 s = 1 := by
      dsimp only [π0]; rw [← Finset.sum_div]; exact div_self hZ0.ne'
    have hpSum := protocolPathProb_sum_one π0 T hπsum hTsum K
    have hpNN : ∀ x : Fin (K + 1) → S, 0 ≤ protocolPathProb π0 T x :=
      protocolPathProb_nonneg π0 T (fun s => div_nonneg (Real.exp_pos _).le hZ0.le) hTnn
    have hdiss : ΔF ≤ ∑ x : Fin (K + 1) → S, protocolPathProb π0 T x * protocolWork E x := by
      have h1 : ∑ x : Fin (K + 1) → S,
          protocolPathProb π0 T x * (1 - β * (protocolWork E x - ΔF)) ≤
          ∑ x : Fin (K + 1) → S,
            protocolPathProb π0 T x * Real.exp (-β * (protocolWork E x - ΔF)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (-β * (protocolWork E x - ΔF))]) (hpNN x)
      have hrhs1 : ∑ x : Fin (K + 1) → S,
          protocolPathProb π0 T x * Real.exp (-β * (protocolWork E x - ΔF)) = 1 := by
        have hfac : ∀ x : Fin (K + 1) → S,
            protocolPathProb π0 T x * Real.exp (-β * (protocolWork E x - ΔF)) =
            Real.exp (β * ΔF) * (protocolPathProb π0 T x * Real.exp (-β * protocolWork E x)) := by
          intro x; rw [show -β * (protocolWork E x - ΔF) = β * ΔF + -β * protocolWork E x by ring,
            Real.exp_add]; ring
        simp_rw [hfac, ← Finset.mul_sum, hjarz, hΔF_eq, ← Real.exp_add]
        simp
      have hlhs1 : ∑ x : Fin (K + 1) → S,
          protocolPathProb π0 T x * (1 - β * (protocolWork E x - ΔF)) =
          1 - β * ((∑ x : Fin (K + 1) → S, protocolPathProb π0 T x * protocolWork E x) - ΔF) := by
        have hrew : ∀ x : Fin (K + 1) → S,
            protocolPathProb π0 T x * (1 - β * (protocolWork E x - ΔF)) =
            protocolPathProb π0 T x - β * (protocolPathProb π0 T x * protocolWork E x) +
            (β * ΔF) * protocolPathProb π0 T x := fun x => by ring
        simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hpSum]
        ring
      rw [hlhs1, hrhs1] at h1
      nlinarith
    exact ⟨hjarz, hΔF_eq, hdiss⟩
  · -- (3) Schnakenberg EP & CTMC H-Theorem
    intro Q π p t hQnn hQsupp hπp hdb hpt hpderiv
    have hsupp_p : ∀ i j, 0 < p t i * Q i j ↔ 0 < p t j * Q j i := fun i j => by
      simp only [mul_pos_iff_of_pos_left (hpt i), mul_pos_iff_of_pos_left (hpt j), hQsupp i j]
    have hnn_term : ∀ i j,
        0 ≤ (p t i * Q i j - p t j * Q j i) * Real.log ((p t i * Q i j) / (p t j * Q j i)) :=
      fun i j => flux_log_nonneg (mul_nonneg (hpt i).le (hQnn i j))
        (mul_nonneg (hpt j).le (hQnn j i)) (hsupp_p i j)
    have hEP_nn : 0 ≤ schnakenbergEP Q (p t) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn_term i j)
    have hEP_zero : schnakenbergEP Q (p t) = 0 ↔ ∀ i j, p t i * Q i j = p t j * Q j i := by
      rw [schnakenbergEP, mul_eq_zero]
      constructor
      · intro h i j
        have hsum0 := h.resolve_left (by norm_num)
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
          Finset.sum_nonneg fun b _ => hnn_term a b)).mp hsum0 i (Finset.mem_univ i)
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hnn_term i b)).mp hi0 j (Finset.mem_univ j)
        exact (flux_log_eq_zero_iff (mul_nonneg (hpt i).le (hQnn i j))
          (mul_nonneg (hpt j).le (hQnn j i)) (hsupp_p i j)).mp hj0
      · intro h; right
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rw [h i j, sub_self, zero_mul]
    have hderiv_each : ∀ i : S,
        HasDerivAt (fun s => p s i * Real.log (p s i / π i))
          ((∑ j : S, (p t j * Q j i - p t i * Q i j)) * (Real.log (p t i / π i) + 1)) t := fun i => by
      have hdiv : HasDerivAt (fun s => p s i / π i)
          ((∑ j : S, (p t j * Q j i - p t i * Q i j)) / π i) t := (hpderiv i).div_const (π i)
      have hlog := (Real.hasDerivAt_log (div_pos (hpt i) (hπp i)).ne').comp t hdiv
      set si : ℝ := ∑ j : S, (p t j * Q j i - p t i * Q i j)
      have hm := (hpderiv i).mul hlog
      refine hm.congr_deriv ?_
      change si * Real.log (p t i / π i) + p t i * ((p t i / π i)⁻¹ * (si / π i)) =
        si * (Real.log (p t i / π i) + 1)
      have hc : p t i * ((p t i / π i)⁻¹ * (si / π i)) = si := by
        field_simp [(hpt i).ne', (hπp i).ne']
      rw [hc]; ring
    have hsum_deriv := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hderiv_each i
    have hval : ∑ i : S, (∑ j : S, (p t j * Q j i - p t i * Q i j)) * (Real.log (p t i / π i) + 1) =
        -schnakenbergEP Q (p t) := by
      have hzero_mass : ∑ i : S, ∑ j : S, (p t j * Q j i - p t i * Q i j) = 0 := by
        simp_rw [Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        ring
      have hlog_sum :
          ∑ i : S, (∑ j : S, (p t j * Q j i - p t i * Q i j)) * (Real.log (p t i / π i) + 1) =
          ∑ i : S, ∑ j : S, (p t j * Q j i - p t i * Q i j) * Real.log (p t i / π i) := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hzero_mass, add_zero, Finset.sum_mul]
      rw [hlog_sum]
      have hsym : ∑ i : S, ∑ j : S, (p t j * Q j i - p t i * Q i j) * Real.log (p t i / π i) =
          -(1 / 2 : ℝ) * ∑ i : S, ∑ j : S,
            (p t i * Q i j - p t j * Q j i) * (Real.log (p t i / π i) - Real.log (p t j / π j)) := by
        have hswap : ∑ i : S, ∑ j : S, (p t j * Q j i - p t i * Q i j) * Real.log (p t i / π i) =
            ∑ i : S, ∑ j : S, (p t i * Q i j - p t j * Q j i) * Real.log (p t j / π j) := by
          rw [Finset.sum_comm]
        have h1 : ∑ i : S, ∑ j : S, (p t j * Q j i - p t i * Q i j) * Real.log (p t i / π i) =
            -(∑ i : S, ∑ j : S, (p t i * Q i j - p t j * Q j i) * Real.log (p t i / π i)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        have h2 : ∑ i : S, ∑ j : S, (p t i * Q i j - p t j * Q j i) *
              (Real.log (p t i / π i) - Real.log (p t j / π j)) =
            (∑ i : S, ∑ j : S, (p t i * Q i j - p t j * Q j i) * Real.log (p t i / π i)) -
            (∑ i : S, ∑ j : S, (p t i * Q i j - p t j * Q j i) * Real.log (p t j / π j)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        linarith
      rw [hsym, schnakenbergEP]
      have hterm_eq : ∀ i j : S,
          (p t i * Q i j - p t j * Q j i) * (Real.log (p t i / π i) - Real.log (p t j / π j)) =
          (p t i * Q i j - p t j * Q j i) * Real.log ((p t i * Q i j) / (p t j * Q j i)) := by
        intro i j
        by_cases hq : Q i j = 0
        · have hqj : Q j i = 0 := by
            by_contra h
            have := (hQsupp i j).mpr (lt_of_le_of_ne (hQnn j i) (Ne.symm h))
            linarith
          simp [hq, hqj]
        · have hqp : 0 < Q i j := lt_of_le_of_ne (hQnn i j) (Ne.symm hq)
          have hqjp : 0 < Q j i := (hQsupp i j).mp hqp
          congr 1
          rw [← Real.log_div (div_pos (hpt i) (hπp i)).ne' (div_pos (hpt j) (hπp j)).ne']
          congr 1
          have hrat : π j / π i = Q i j / Q j i := by
            have := hdb i j; field_simp [(hπp i).ne', hqjp.ne'] at this ⊢; linarith
          calc (p t i / π i) / (p t j / π j) = (p t i / p t j) * (π j / π i) := by
                field_simp [(hπp i).ne', (hπp j).ne', (hpt j).ne']
            _ = (p t i / p t j) * (Q i j / Q j i) := by rw [hrat]
            _ = (p t i * Q i j) / (p t j * Q j i) := by field_simp [(hpt j).ne', hqjp.ne']
      simp_rw [hterm_eq]; ring
    refine ⟨hEP_nn, hEP_zero, ?_⟩
    exact hsum_deriv.congr_deriv hval
  · -- (4) Barato–Seifert TUR on unicyclic N-ring
    intro N kPos kNeg hN hkP hkN hne J D σdot
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let t := kPos / kNeg
    have ht_pos : 0 < t := div_pos hkP hkN
    have ht_ne : t ≠ 1 := fun h => hne ((div_eq_one_iff_eq hkN.ne').mp h)
    have htur := (tur_elem_ineq ht_pos).2 ht_ne
    have hσ_pos : 0 < σdot := by
      dsimp only [σdot]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact mul_pos_of_neg_of_neg (by linarith)
          (Real.log_neg ht_pos ((div_lt_one hkN).mpr hlt))
      · exact mul_pos (by linarith) (Real.log_pos ((one_lt_div hkN).mpr hgt))
    refine ⟨hσ_pos, ?_⟩
    have hJ_sq : 0 < J ^ 2 := sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hne) hN_pos.ne')
    rw [lt_div_iff₀ hJ_sq]
    have hlhs : 2 * J ^ 2 = 2 * (kPos - kNeg) ^ 2 / (N : ℝ) ^ 2 := by dsimp only [J]; ring
    have hrhs : σdot * (2 * D) = (kPos ^ 2 - kNeg ^ 2) * Real.log t / (N : ℝ) ^ 2 := by
      dsimp only [σdot, D, t]; field_simp [hN_pos.ne']; ring
    rw [hlhs, hrhs]
    refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos hN_pos)
    have hscale : kNeg ^ 2 * (2 * (t - 1) ^ 2) < kNeg ^ 2 * ((t ^ 2 - 1) * Real.log t) :=
      mul_lt_mul_of_pos_left htur (sq_pos_of_pos hkN)
    have he1 : kNeg ^ 2 * (2 * (t - 1) ^ 2) = 2 * (kPos - kNeg) ^ 2 := by
      dsimp only [t]; field_simp [hkN.ne']
    have he2 : kNeg ^ 2 * ((t ^ 2 - 1) * Real.log t) = (kPos ^ 2 - kNeg ^ 2) * Real.log t := by
      dsimp only [t]; field_simp [hkN.ne']
    linarith

/-! ## Section 2: 1D Ising Transfer Matrix & RG, 2D Kramers–Wannier & Wilson–Fisher -/

/-- `2 × 2` 1D Ising transfer matrix. -/
noncomputable def isingT (K h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![Real.exp (K + h), Real.exp (-K)], ![Real.exp (-K), Real.exp (K - h)]]

/-- Larger eigenvalue of `isingT K h`. -/
noncomputable def isingLamP (K h : ℝ) : ℝ :=
  Real.exp K * Real.cosh h + Real.sqrt (Real.exp (2 * K) * Real.sinh h ^ 2 + Real.exp (-2 * K))

/-- Smaller eigenvalue of `isingT K h`. -/
noncomputable def isingLamM (K h : ℝ) : ℝ :=
  Real.exp K * Real.cosh h - Real.sqrt (Real.exp (2 * K) * Real.sinh h ^ 2 + Real.exp (-2 * K))

/-- Zero-field 1D Ising correlation length `ξ(K) = -1 / log(tanh K)`. -/
noncomputable def isingXi (K : ℝ) : ℝ := -1 / Real.log (Real.tanh K)

/-- Exact 1D Ising decimation RG map `K' = ½ log(cosh(2K))` (`tanh K' = tanh² K`). -/
noncomputable def isingRG (K : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (Real.cosh (2 * K))

/-- 2D Ising Kramers–Wannier self-duality map satisfying `sinh(2K) sinh(2 K*) = 1`. -/
noncomputable def kwDual (K : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((Real.sinh (2 * K))⁻¹ + Real.sqrt (((Real.sinh (2 * K))⁻¹) ^ 2 + 1))

private lemma mat2_trace_pow (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ)
    (htr : A.trace = a + b) (hdet : A.det = a * b) :
    ∀ N : ℕ, (A ^ N).trace = a ^ N + b ^ N := by
  have hch : A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Matrix.diag] <;>
      ring
  intro N
  induction N using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [Matrix.trace]; norm_num
    | 1 => simpa [pow_one] using htr
    | k + 2 =>
      have hpow : A ^ (k + 2) = A.trace • A ^ (k + 1) - A.det • A ^ k := by
        calc A ^ (k + 2) = (A * A) * A ^ k := by rw [pow_succ', pow_succ', ← Matrix.mul_assoc]
          _ = (A.trace • A - A.det • 1) * A ^ k := by rw [hch]
          _ = A.trace • (A * A ^ k) - A.det • A ^ k := by
                rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
          _ = A.trace • A ^ (k + 1) - A.det • A ^ k := by rw [← pow_succ']
      rw [hpow, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        htr, hdet, ih (k + 1) (by omega), ih k (by omega)]
      ring

private lemma sinh_two_kwDual {K : ℝ} (hK : 0 < K) :
    Real.sinh (2 * kwDual K) = (Real.sinh (2 * K))⁻¹ := by
  have hs : 0 < Real.sinh (2 * K) := Real.sinh_pos_iff.mpr (by linarith)
  set u := (Real.sinh (2 * K))⁻¹
  set y := u + Real.sqrt (u ^ 2 + 1)
  have hsq : 0 ≤ u ^ 2 + 1 := by positivity
  have hy_pos : 0 < y := by positivity
  have hy_inv : y⁻¹ = Real.sqrt (u ^ 2 + 1) - u := by
    refine (inv_eq_of_mul_eq_one_right ?_)
    have : y * (Real.sqrt (u ^ 2 + 1) - u) = (Real.sqrt (u ^ 2 + 1)) ^ 2 - u ^ 2 := by
      dsimp only [y]; ring
    rw [this, Real.sq_sqrt hsq]; ring
  rw [kwDual, show 2 * ((1 / 2 : ℝ) * Real.log y) = Real.log y by ring,
    Real.sinh_eq, Real.exp_log hy_pos, Real.exp_neg, Real.exp_log hy_pos, hy_inv]
  dsimp only [y]; ring

private lemma wilson_fisher_aux (ε b u0 : ℝ) (hb : 0 < b) (hu0 : 0 < u0) :
    (ε < 0 →
      let u : ℝ → ℝ := fun t => u0 * Real.exp (ε * t) / (1 + (b * u0 / (-ε)) * (1 - Real.exp (ε * t)))
      (∀ t ≥ 0, 0 < u t ∧ u t ≤ u0 * Real.exp (ε * t) ∧ HasDerivAt u (ε * u t - b * u t ^ 2) t) ∧
      Tendsto u atTop (nhds 0)) ∧
    (ε = 0 →
      let u : ℝ → ℝ := fun t => u0 / (1 + b * u0 * t)
      (∀ t ≥ 0, 0 < u t ∧ HasDerivAt u (-b * u t ^ 2) t) ∧
      Tendsto u atTop (nhds 0)) ∧
    (0 < ε →
      let u : ℝ → ℝ := fun t => (ε / b) / (1 + (ε / (b * u0) - 1) * Real.exp (-ε * t))
      (∀ t ≥ 0, 0 < u t ∧ HasDerivAt u (ε * u t - b * u t ^ 2) t) ∧
      Tendsto u atTop (nhds (ε / b)) ∧
      HasDerivAt (fun v => ε * v - b * v ^ 2) (-ε) (ε / b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hε u
    have hden_ge : ∀ t ≥ 0, 1 ≤ 1 + (b * u0 / (-ε)) * (1 - Real.exp (ε * t)) := fun t ht => by
      have hexp_le : Real.exp (ε * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have : 0 ≤ (b * u0 / (-ε)) * (1 - Real.exp (ε * t)) :=
        mul_nonneg (div_nonneg (mul_nonneg hb.le hu0.le) (by linarith)) (by linarith)
      linarith
    refine ⟨fun t ht => ?_, ?_⟩
    · have hd : 0 < 1 + (b * u0 / (-ε)) * (1 - Real.exp (ε * t)) := by linarith [hden_ge t ht]
      have hu_pos : 0 < u t := div_pos (mul_pos hu0 (Real.exp_pos _)) hd
      have hu_le : u t ≤ u0 * Real.exp (ε * t) := div_le_self (mul_pos hu0 (Real.exp_pos _)).le (hden_ge t ht)
      have hnum : HasDerivAt (fun s => u0 * Real.exp (ε * s)) (u0 * (Real.exp (ε * t) * ε)) t := by
        simpa using (((hasDerivAt_id t).const_mul ε).exp).const_mul u0
      have hden : HasDerivAt (fun s => 1 + (b * u0 / (-ε)) * (1 - Real.exp (ε * s)))
          ((b * u0 / (-ε)) * -(Real.exp (ε * t) * ε)) t := by
        simpa using ((((hasDerivAt_id t).const_mul ε).exp).const_sub 1).const_mul (b * u0 / (-ε)) |>.const_add 1
      refine ⟨hu_pos, hu_le, (hnum.div hden hd.ne').congr_deriv ?_⟩
      dsimp only [u]
      field_simp [hd.ne', show ε ≠ 0 by linarith]
    · have hnum_lim : Tendsto (fun t : ℝ => u0 * Real.exp (ε * t)) atTop (nhds 0) := by
        have : Tendsto (fun t : ℝ => ε * t) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg hε
        simpa using (Real.tendsto_exp_atBot.comp this).const_mul u0
      refine squeeze_zero' ?_ ?_ hnum_lim
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact (div_pos (mul_pos hu0 (Real.exp_pos _)) (by linarith [hden_ge t ht])).le
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact div_le_self (mul_pos hu0 (Real.exp_pos _)).le (hden_ge t ht)
  · rintro rfl u
    refine ⟨fun t ht => ?_, ?_⟩
    · have hd : 0 < 1 + b * u0 * t := by positivity
      refine ⟨div_pos hu0 hd, ?_⟩
      have hden : HasDerivAt (fun s => 1 + b * u0 * s) (b * u0) t := by
        simpa using ((hasDerivAt_id t).const_mul (b * u0)).const_add 1
      convert (hasDerivAt_const t u0).div hden hd.ne' using 1
      dsimp only [u]; field_simp [hd.ne']; ring
    · have hden_lim : Tendsto (fun t : ℝ => 1 + b * u0 * t) atTop atTop :=
        tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop (mul_pos hb hu0))
      exact tendsto_const_nhds.div_atTop hden_lim
  · intro hε u
    have hden_pos : ∀ t ≥ 0, 0 < 1 + (ε / (b * u0) - 1) * Real.exp (-ε * t) := fun t ht => by
      have hle : Real.exp (-ε * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hpos_r : 0 < ε / (b * u0) := div_pos hε (mul_pos hb hu0)
      nlinarith [Real.exp_pos (-ε * t)]
    refine ⟨fun t ht => ?_, ?_, ?_⟩
    · have hd := hden_pos t ht
      refine ⟨div_pos (div_pos hε hb) hd, ?_⟩
      have hden : HasDerivAt (fun s => 1 + (ε / (b * u0) - 1) * Real.exp (-ε * s))
          ((ε / (b * u0) - 1) * (Real.exp (-ε * t) * -ε)) t := by
        simpa using ((((hasDerivAt_id t).const_mul (-ε)).exp).const_mul (ε / (b * u0) - 1)).const_add 1
      convert (hasDerivAt_const t (ε / b)).div hden hd.ne' using 1
      dsimp only [u]; field_simp [hd.ne', hb.ne']; ring
    · have hexp0 : Tendsto (fun t : ℝ => Real.exp (-ε * t)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      have hden1 : Tendsto (fun t : ℝ => 1 + (ε / (b * u0) - 1) * Real.exp (-ε * t)) atTop (nhds 1) := by
        simpa using (hexp0.const_mul (ε / (b * u0) - 1)).const_add 1
      simpa [u] using (tendsto_const_nhds (x := ε / b)).div hden1 one_ne_zero
    · have h1 : HasDerivAt (fun v => ε * v) ε (ε / b) := by
        simpa using (hasDerivAt_id (ε / b)).const_mul ε
      have h2 : HasDerivAt (fun v => b * v ^ 2) (b * (2 * (ε / b))) (ε / b) := by
        simpa using ((hasDerivAt_pow 2 (ε / b)).const_mul b)
      convert h1.sub h2 using 1
      field_simp [hb.ne']; ring

private lemma ising_decimation_rg_aux (K : ℝ) :
    isingT K 0 * isingT K 0 = (2 * Real.sqrt (Real.cosh (2 * K))) • isingT (isingRG K) 0 ∧
    Real.tanh (isingRG K) = Real.tanh K ^ 2 ∧
    (∀ t : ℕ, Real.tanh (isingRG^[t] K) = Real.tanh K ^ (2 ^ t)) ∧
    (0 ≤ K → Tendsto (fun t : ℕ => isingRG^[t] K) atTop (nhds 0)) := by
  have hc_pos : 0 < Real.cosh (2 * K) := Real.cosh_pos _
  have hexp_rg : Real.exp (isingRG K) = Real.sqrt (Real.cosh (2 * K)) := by
    have hsq : Real.exp (isingRG K) ^ 2 = Real.cosh (2 * K) := by
      rw [← Real.exp_nat_mul, isingRG, show (2 : ℕ) * ((1 / 2 : ℝ) * Real.log (Real.cosh (2 * K))) =
        Real.log (Real.cosh (2 * K)) by push_cast; ring, Real.exp_log hc_pos]
    rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
  have hmat : isingT K 0 * isingT K 0 = (2 * Real.sqrt (Real.cosh (2 * K))) • isingT (isingRG K) 0 := by
    have hsq_pos : 0 < Real.sqrt (Real.cosh (2 * K)) := Real.sqrt_pos.mpr hc_pos
    have hE2 : Real.exp K * Real.exp K = Real.exp (2 * K) := by rw [← Real.exp_add]; congr 1; ring
    have hEi2 : Real.exp (-K) * Real.exp (-K) = Real.exp (-(2 * K)) := by
      rw [← Real.exp_add]; congr 1; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [isingT, Matrix.mul_apply, Fin.sum_univ_two, hexp_rg, Real.exp_neg]
    · rw [← Real.exp_neg, hE2, hEi2,
        show 2 * Real.sqrt (Real.cosh (2 * K)) * Real.sqrt (Real.cosh (2 * K)) =
          2 * Real.sqrt (Real.cosh (2 * K)) ^ 2 by ring,
        Real.sq_sqrt hc_pos.le, Real.cosh_eq]; ring
    · field_simp [hsq_pos.ne']; norm_num
    · field_simp [hsq_pos.ne']; norm_num
    · rw [← Real.exp_neg, hE2, hEi2,
        show 2 * Real.sqrt (Real.cosh (2 * K)) * Real.sqrt (Real.cosh (2 * K)) =
          2 * Real.sqrt (Real.cosh (2 * K)) ^ 2 by ring,
        Real.sq_sqrt hc_pos.le, Real.cosh_eq]; ring
  have htanh_rg : ∀ x : ℝ, Real.tanh (isingRG x) = Real.tanh x ^ 2 := fun x => by
    have hcx : 0 < Real.cosh (2 * x) := Real.cosh_pos _
    have hex2 : Real.exp (2 * isingRG x) = Real.cosh (2 * x) := by
      rw [isingRG, show 2 * ((1 / 2 : ℝ) * Real.log (Real.cosh (2 * x))) =
        Real.log (Real.cosh (2 * x)) by ring, Real.exp_log hcx]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h1 : (Real.exp (isingRG x) - Real.exp (-isingRG x)) /
        (Real.exp (isingRG x) + Real.exp (-isingRG x)) =
        (Real.exp (2 * isingRG x) - 1) / (Real.exp (2 * isingRG x) + 1) := by
      have hmul : Real.exp (isingRG x) * Real.exp (isingRG x) = Real.exp (2 * isingRG x) := by
        rw [← Real.exp_add]; congr 1; ring
      have he_ne : Real.exp (isingRG x) ≠ 0 := (Real.exp_pos _).ne'
      rw [Real.exp_neg]
      field_simp [he_ne, show Real.exp (isingRG x) + (Real.exp (isingRG x))⁻¹ ≠ 0 by positivity,
        show Real.exp (2 * isingRG x) + 1 ≠ 0 by positivity]
      nlinarith [hmul]
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), h1, hex2, Real.cosh_eq]
    have hm1 : Real.exp x * Real.exp x = Real.exp (2 * x) := by rw [← Real.exp_add]; congr 1; ring
    have hm2 : Real.exp (-x) * Real.exp (-x) = Real.exp (-(2 * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hm3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    field_simp [show (Real.exp (2 * x) + Real.exp (-(2 * x))) / 2 + 1 ≠ 0 by positivity,
      show (Real.exp x + Real.exp (-x)) / 2 ≠ 0 by positivity]
    nlinarith [hm1, hm2, hm3]
  have hiter : ∀ t : ℕ, Real.tanh (isingRG^[t] K) = Real.tanh K ^ (2 ^ t) := fun t => by
    induction t with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', htanh_rg, ih, ← pow_mul, pow_succ]
  have hlim : 0 ≤ K → Tendsto (fun t : ℕ => isingRG^[t] K) atTop (nhds 0) := fun hK => by
    have ht_nn : 0 ≤ Real.tanh K := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr hK) (Real.cosh_pos K).le
    have ht_lt : Real.tanh K < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos K), Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-K)]
    have hpow_lim : Tendsto (fun t : ℕ => Real.tanh K ^ (2 ^ t)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one ht_nn ht_lt).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
    have hrecover : ∀ x : ℝ, 0 ≤ x →
        x = (1 / 2 : ℝ) * Real.log ((1 + Real.tanh x) / (1 - Real.tanh x)) := fun x _ => by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hpos1 : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
      have heq : (1 + (Real.exp x - Real.exp (-x)) / 2 / ((Real.exp x + Real.exp (-x)) / 2)) /
          (1 - (Real.exp x - Real.exp (-x)) / 2 / ((Real.exp x + Real.exp (-x)) / 2)) =
          Real.exp (2 * x) := by
        rw [show Real.exp (2 * x) = Real.exp x / Real.exp (-x) by
          rw [← Real.exp_sub]; congr 1; ring]
        field_simp [hpos1, (Real.exp_pos (-x)).ne']
        ring
      rw [heq, Real.log_exp]; ring
    have hnn_iter : ∀ t : ℕ, 0 ≤ isingRG^[t] K := fun t => by
      induction t with
      | zero => exact hK
      | succ k _ =>
        rw [Function.iterate_succ_apply', isingRG]
        exact mul_nonneg (by norm_num) (Real.log_nonneg (Real.one_le_cosh _))
    have heq_fn : (fun t : ℕ => isingRG^[t] K) =
        (fun t : ℕ => (1 / 2 : ℝ) * Real.log ((1 + Real.tanh K ^ (2 ^ t)) / (1 - Real.tanh K ^ (2 ^ t)))) := by
      funext t; rw [hrecover _ (hnn_iter t), hiter t]
    rw [heq_fn]
    have h1 : Tendsto (fun t : ℕ => (1 + Real.tanh K ^ (2 ^ t)) / (1 - Real.tanh K ^ (2 ^ t)))
        atTop (nhds ((1 + 0) / (1 - 0))) :=
      (tendsto_const_nhds.add hpow_lim).div (tendsto_const_nhds.sub hpow_lim) (by norm_num)
    have h2 := (Real.continuousAt_log (by norm_num : ((1 + 0) / (1 - 0) : ℝ) ≠ 0)).tendsto.comp h1
    simpa using h2.const_mul (1 / 2 : ℝ)
  exact ⟨hmat, htanh_rg K, hiter, hlim⟩

/-- **Master Theorem 2 (`D54`)**: Exact 1D Ising transfer matrix & correlation length,
exact decimation RG flow proving no finite-`T` transition in 1D, exact 2D Kramers–Wannier
self-duality fixed point `K_c = ½ log(1 + √2)`, and Wilson–Fisher `φ⁴` 1-loop RG trichotomy. -/
theorem ising_rg_kramers_wannier_and_wilson_fisher :
    -- (1) Exact 1D Ising transfer matrix eigenvalues & partition function for ALL `N : ℕ`
    (∀ K h : ℝ,
      isingLamP K h + isingLamM K h = (isingT K h).trace ∧
      isingLamP K h * isingLamM K h = (isingT K h).det ∧
      (isingT K h).det = 2 * Real.sinh (2 * K) ∧
      ∀ N : ℕ, ((isingT K h) ^ N).trace = isingLamP K h ^ N + isingLamM K h ^ N) ∧
    -- (2) Zero-field correlation length bounds & `K → ∞` divergence
    (∀ K : ℝ, 0 < K →
      isingLamP K 0 = 2 * Real.cosh K ∧
      isingLamM K 0 = 2 * Real.sinh K ∧
      isingLamM K 0 / isingLamP K 0 = Real.tanh K ∧
      0 < isingXi K ∧
      isingXi K ≤ (1 / 2 : ℝ) * Real.exp (2 * K) ∧
      (Real.exp (-2 * K) ≤ 1 / 2 → (1 / 4 : ℝ) * Real.exp (2 * K) ≤ isingXi K) ∧
      (∀ r : ℕ, Real.exp (-(r : ℝ) / isingXi K) = Real.tanh K ^ r)) ∧
    Tendsto isingXi atTop atTop ∧
    -- (3) Exact 1D Ising decimation RG (`tanh K' = tanh² K`) & flow to `K = 0`
    (∀ K : ℝ,
      isingT K 0 * isingT K 0 = (2 * Real.sqrt (Real.cosh (2 * K))) • isingT (isingRG K) 0 ∧
      Real.tanh (isingRG K) = Real.tanh K ^ 2 ∧
      (∀ t : ℕ, Real.tanh (isingRG^[t] K) = Real.tanh K ^ (2 ^ t)) ∧
      (0 ≤ K → Tendsto (fun t : ℕ => isingRG^[t] K) atTop (nhds 0))) ∧
    -- (4) Exact 2D Ising Kramers–Wannier self-duality & unique fixed point `½ log(1 + √2)`
    (∀ K : ℝ, 0 < K →
      0 < kwDual K ∧
      Real.sinh (2 * K) * Real.sinh (2 * kwDual K) = 1 ∧
      kwDual (kwDual K) = K ∧
      (kwDual K = K ↔ K = (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2))) ∧
    -- (5) Wilson–Fisher `φ⁴` 1-loop RG ODE `u' = ε u - b u²` (`b > 0, u₀ > 0`) 3-regime solution
    (∀ ε b u0 : ℝ, 0 < b → 0 < u0 →
      (ε < 0 →
        let u : ℝ → ℝ := fun t => u0 * Real.exp (ε * t) / (1 + (b * u0 / (-ε)) * (1 - Real.exp (ε * t)))
        (∀ t ≥ 0, 0 < u t ∧ u t ≤ u0 * Real.exp (ε * t) ∧ HasDerivAt u (ε * u t - b * u t ^ 2) t) ∧
        Tendsto u atTop (nhds 0)) ∧
      (ε = 0 →
        let u : ℝ → ℝ := fun t => u0 / (1 + b * u0 * t)
        (∀ t ≥ 0, 0 < u t ∧ HasDerivAt u (-b * u t ^ 2) t) ∧
        Tendsto u atTop (nhds 0)) ∧
      (0 < ε →
        let u : ℝ → ℝ := fun t => (ε / b) / (1 + (ε / (b * u0) - 1) * Real.exp (-ε * t))
        (∀ t ≥ 0, 0 < u t ∧ HasDerivAt u (ε * u t - b * u t ^ 2) t) ∧
        Tendsto u atTop (nhds (ε / b)) ∧
        HasDerivAt (fun v => ε * v - b * v ^ 2) (-ε) (ε / b))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Transfer matrix eigenvalues & partition function
    intro K h
    have htr_eq : (isingT K h).trace = isingLamP K h + isingLamM K h := by
      simp only [isingT, isingLamP, isingLamM, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.cosh_eq, Real.exp_add,
        sub_eq_add_neg, Real.exp_neg]
      ring
    have hdet_sinh : (isingT K h).det = 2 * Real.sinh (2 * K) := by
      simp only [isingT, Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.sinh_eq]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1 <;> ring_nf
    have hdet_eq : (isingT K h).det = isingLamP K h * isingLamM K h := by
      rw [hdet_sinh, isingLamP, isingLamM]
      have hsq : 0 ≤ Real.exp (2 * K) * Real.sinh h ^ 2 + Real.exp (-2 * K) := by positivity
      have hprod : (Real.exp K * Real.cosh h + Real.sqrt (Real.exp (2 * K) * Real.sinh h ^ 2 + Real.exp (-2 * K))) *
          (Real.exp K * Real.cosh h - Real.sqrt (Real.exp (2 * K) * Real.sinh h ^ 2 + Real.exp (-2 * K))) =
          (Real.exp K) ^ 2 * Real.cosh h ^ 2 -
            (Real.sqrt (Real.exp (2 * K) * Real.sinh h ^ 2 + Real.exp (-2 * K))) ^ 2 := by ring
      rw [hprod, Real.sq_sqrt hsq, ← Real.exp_nat_mul, show (2 : ℕ) * K = 2 * K by norm_num, Real.sinh_eq]
      have hch := Real.cosh_sq_sub_sinh_sq h
      rw [Real.sinh_eq] at hch ⊢
      have : Real.exp (2 * K) * Real.cosh h ^ 2 - Real.exp (2 * K) * ((Real.exp h - Real.exp (-h)) / 2) ^ 2 =
          Real.exp (2 * K) := by
        calc Real.exp (2 * K) * Real.cosh h ^ 2 - Real.exp (2 * K) * ((Real.exp h - Real.exp (-h)) / 2) ^ 2
            = Real.exp (2 * K) * (Real.cosh h ^ 2 - ((Real.exp h - Real.exp (-h)) / 2) ^ 2) := by ring
          _ = Real.exp (2 * K) := by rw [hch, mul_one]
      rw [show (-2 : ℝ) * K = -(2 * K) by ring]; linarith
    exact ⟨htr_eq.symm, hdet_eq.symm, hdet_sinh, fun N => mat2_trace_pow _ _ _ htr_eq hdet_eq N⟩
  · -- (2) Zero-field correlation length
    intro K hK
    have hsq : Real.sqrt (Real.exp (2 * K) * Real.sinh 0 ^ 2 + Real.exp (-2 * K)) = Real.exp (-K) := by
      simp only [Real.sinh_zero, sq, mul_zero, zero_add]
      rw [show Real.exp (-2 * K) = (Real.exp (-K)) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; ring]
      exact Real.sqrt_sq (Real.exp_pos _).le
    have hlp : isingLamP K 0 = 2 * Real.cosh K := by
      rw [isingLamP, Real.cosh_zero, mul_one, hsq, Real.cosh_eq]; ring
    have hlm : isingLamM K 0 = 2 * Real.sinh K := by
      rw [isingLamM, Real.cosh_zero, mul_one, hsq, Real.sinh_eq]; ring
    have hrat : isingLamM K 0 / isingLamP K 0 = Real.tanh K := by
      rw [hlm, hlp, Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos K).ne']
    have htanh_pos : 0 < Real.tanh K := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hK) (Real.cosh_pos K)
    have htanh_lt : Real.tanh K < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos K), Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-K)]
    have hneglog_pos : 0 < -Real.log (Real.tanh K) := by
      linarith [Real.log_neg htanh_pos htanh_lt]
    have hxi_pos : 0 < isingXi K := by
      rw [isingXi, show -1 / Real.log (Real.tanh K) = 1 / (-Real.log (Real.tanh K)) by ring]
      exact div_pos one_pos hneglog_pos
    set x := Real.exp (-2 * K)
    have hx_pos : 0 < x := Real.exp_pos _
    have hx_lt1 : x < 1 := by
      rw [show (1 : ℝ) = Real.exp 0 by simp]; exact Real.exp_lt_exp.mpr (by linarith)
    have htanh_x : Real.tanh K = (1 - x) / (1 + x) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hxK : x * Real.exp K = Real.exp (-K) := by
        dsimp only [x]; rw [← Real.exp_add]; congr 1; ring
      have heK : Real.exp K ≠ 0 := (Real.exp_pos K).ne'
      field_simp [heK, show Real.exp K + Real.exp (-K) ≠ 0 by positivity,
        show 1 + x ≠ 0 by positivity]
      nlinarith [hxK]
    have hlog_eq : -Real.log (Real.tanh K) = Real.log ((1 + x) / (1 - x)) := by
      rw [htanh_x, ← Real.log_inv, inv_div]
    have hxi_ub : isingXi K ≤ (1 / 2 : ℝ) * Real.exp (2 * K) := by
      have hf_ge : ∀ s : ℝ, 0 ≤ s → s < 1 → 2 * s ≤ Real.log ((1 + s) / (1 - s)) := fun s hs hs1 => by
        let φ : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u) - 2 * u
        have hmono : MonotoneOn φ (Set.Icc 0 s) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
            (((Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
                (fun u hu => show (0 : ℝ) < 1 + u by linarith [hu.1] |>.ne')).sub
              (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
                (fun u hu => show (0 : ℝ) < 1 - u by linarith [hu.2] |>.ne'))).sub
              (continuousOn_const.mul continuousOn_id))
            (fun u hu => by
              rw [interior_Icc] at hu
              have h1 := ((Real.hasDerivAt_log (show 1 + u ≠ 0 by linarith [hu.1])).comp u
                ((hasDerivAt_id u).const_add 1)).sub
                ((Real.hasDerivAt_log (show 1 - u ≠ 0 by linarith [hu.2])).comp u
                ((hasDerivAt_id u).const_sub 1)) |>.sub ((hasDerivAt_id u).const_mul 2)
              exact h1.differentiableAt.differentiableWithinAt)
            (fun u hu => by
              rw [interior_Icc] at hu
              have h1 := ((Real.hasDerivAt_log (show 1 + u ≠ 0 by linarith [hu.1])).comp u
                ((hasDerivAt_id u).const_add 1)).sub
                ((Real.hasDerivAt_log (show 1 - u ≠ 0 by linarith [hu.2])).comp u
                ((hasDerivAt_id u).const_sub 1)) |>.sub ((hasDerivAt_id u).const_mul 2)
              have hd1 : HasDerivAt φ ((1 + u)⁻¹ * 1 - (1 - u)⁻¹ * -1 - 2 * 1) u := h1
              rw [hd1.deriv]
              have hden1 : 0 < 1 + u := by linarith [hu.1]
              have hden2 : 0 < 1 - u := by linarith [hu.2]
              have hcalc : (1 + u)⁻¹ * 1 - (1 - u)⁻¹ * -1 - 2 * 1 =
                  2 * u ^ 2 / ((1 + u) * (1 - u)) := by
                field_simp [hden1.ne', hden2.ne']; ring
              rw [hcalc]
              exact div_nonneg (by positivity) (mul_nonneg hden1.le hden2.le))
        have hle := hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
        have hφ0 : φ 0 = 0 := by simp [φ]
        rw [hφ0] at hle
        rw [Real.log_div (by linarith) (by linarith)]
        dsimp only [φ] at hle; linarith
      have hge := hf_ge x hx_pos.le hx_lt1
      rw [isingXi, show -1 / Real.log (Real.tanh K) = 1 / (-Real.log (Real.tanh K)) by ring, hlog_eq]
      calc 1 / Real.log ((1 + x) / (1 - x)) ≤ 1 / (2 * x) :=
            one_div_le_one_div_of_le (by positivity) hge
        _ = (1 / 2 : ℝ) * Real.exp (2 * K) := by
            dsimp only [x]; rw [show (-2 : ℝ) * K = -(2 * K) by ring, Real.exp_neg]; field_simp [(Real.exp_pos (2 * K)).ne']
    have hxi_lb : Real.exp (-2 * K) ≤ 1 / 2 → (1 / 4 : ℝ) * Real.exp (2 * K) ≤ isingXi K := fun hx_le => by
      have hlog_ub : Real.log ((1 + x) / (1 - x)) ≤ 4 * x := by
        have h1 : (1 + x) / (1 - x) = 1 + 2 * x / (1 - x) := by
          field_simp [show 1 - x ≠ 0 by linarith]; ring
        rw [h1]
        have h2 := Real.log_le_sub_one_of_pos (add_pos one_pos (div_pos (by linarith : 0 < 2 * x) (by linarith : 0 < 1 - x)))
        have h3 : 2 * x / (1 - x) ≤ 4 * x := by
          rw [div_le_iff₀ (show 0 < 1 - x by linarith)]; nlinarith
        linarith
      rw [isingXi, show -1 / Real.log (Real.tanh K) = 1 / (-Real.log (Real.tanh K)) by ring, hlog_eq]
      calc (1 / 4 : ℝ) * Real.exp (2 * K) = 1 / (4 * x) := by
            dsimp only [x]; rw [show (-2 : ℝ) * K = -(2 * K) by ring, Real.exp_neg]; field_simp [(Real.exp_pos (2 * K)).ne']
        _ ≤ 1 / Real.log ((1 + x) / (1 - x)) :=
            one_div_le_one_div_of_le (by rw [← hlog_eq]; exact hneglog_pos) hlog_ub
    have hcorr : ∀ r : ℕ, Real.exp (-(r : ℝ) / isingXi K) = Real.tanh K ^ r := fun r => by
      rw [isingXi, show -(r : ℝ) / (-1 / Real.log (Real.tanh K)) = (r : ℝ) * Real.log (Real.tanh K) by
        field_simp [hneglog_pos.ne'], Real.exp_nat_mul, Real.exp_log htanh_pos]
    exact ⟨hlp, hlm, hrat, hxi_pos, hxi_ub, hxi_lb, hcorr⟩
  · -- `isingXi K → +∞`
    have hlow : Tendsto (fun K : ℝ => (1 / 4 : ℝ) * Real.exp (2 * K)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num)))
    refine tendsto_atTop_mono' atTop ?_ hlow
    filter_upwards [eventually_ge_atTop (Real.log 2 / 2)] with K hK
    have hx_le : Real.exp (-2 * K) ≤ 1 / 2 := by
      calc Real.exp (-2 * K) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hKp : 0 < K := by linarith
    have hsq : Real.exp (-2 * K) ≤ 1 / 2 → (1 / 4 : ℝ) * Real.exp (2 * K) ≤ isingXi K := by
      intro hle
      set x := Real.exp (-2 * K)
      have hx_pos : 0 < x := Real.exp_pos _
      have htanh_pos : 0 < Real.tanh K := by
        rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hKp) (Real.cosh_pos K)
      have htanh_lt : Real.tanh K < 1 := by
        rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos K), Real.sinh_eq, Real.cosh_eq]
        linarith [Real.exp_pos (-K)]
      have hneglog_pos : 0 < -Real.log (Real.tanh K) := by linarith [Real.log_neg htanh_pos htanh_lt]
      have htanh_x : Real.tanh K = (1 - x) / (1 + x) := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        have hxK : x * Real.exp K = Real.exp (-K) := by
          dsimp only [x]; rw [← Real.exp_add]; congr 1; ring
        field_simp [(Real.exp_pos K).ne', show Real.exp K + Real.exp (-K) ≠ 0 by positivity,
          show 1 + x ≠ 0 by positivity]
        nlinarith [hxK]
      have hlog_eq : -Real.log (Real.tanh K) = Real.log ((1 + x) / (1 - x)) := by
        rw [htanh_x, ← Real.log_inv, inv_div]
      have hlog_ub : Real.log ((1 + x) / (1 - x)) ≤ 4 * x := by
        have h1 : (1 + x) / (1 - x) = 1 + 2 * x / (1 - x) := by
          field_simp [show 1 - x ≠ 0 by linarith]; ring
        rw [h1]
        have h2 := Real.log_le_sub_one_of_pos (add_pos one_pos (div_pos (by linarith : 0 < 2 * x) (by linarith : 0 < 1 - x)))
        have h3 : 2 * x / (1 - x) ≤ 4 * x := by
          rw [div_le_iff₀ (show 0 < 1 - x by linarith)]; nlinarith
        linarith
      rw [isingXi, show -1 / Real.log (Real.tanh K) = 1 / (-Real.log (Real.tanh K)) by ring, hlog_eq]
      calc (1 / 4 : ℝ) * Real.exp (2 * K) = 1 / (4 * x) := by
            dsimp only [x]; rw [show (-2 : ℝ) * K = -(2 * K) by ring, Real.exp_neg]; field_simp [(Real.exp_pos (2 * K)).ne']
        _ ≤ 1 / Real.log ((1 + x) / (1 - x)) :=
            one_div_le_one_div_of_le (by rw [← hlog_eq]; exact hneglog_pos) hlog_ub
    exact hsq hx_le
  · -- (3) Exact 1D Ising decimation RG
    exact ising_decimation_rg_aux
  · -- (4) 2D Ising Kramers–Wannier self-duality
    intro K hK
    have hs : 0 < Real.sinh (2 * K) := Real.sinh_pos_iff.mpr (by linarith)
    have hsinh_dual : Real.sinh (2 * kwDual K) = (Real.sinh (2 * K))⁻¹ := sinh_two_kwDual hK
    have hdual_pos : 0 < kwDual K := by
      have : 0 < Real.sinh (2 * kwDual K) := by rw [hsinh_dual]; exact inv_pos.mpr hs
      have := Real.sinh_pos_iff.mp this
      linarith
    have hprod : Real.sinh (2 * K) * Real.sinh (2 * kwDual K) = 1 := by
      rw [hsinh_dual, mul_inv_cancel₀ hs.ne']
    have hinvol : kwDual (kwDual K) = K := by
      have h1 : Real.sinh (2 * kwDual (kwDual K)) = Real.sinh (2 * K) := by
        rw [sinh_two_kwDual hdual_pos, hsinh_dual, inv_inv]
      have := Real.sinh_strictMono.injective h1
      linarith
    have hfp : kwDual K = K ↔ K = (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2) := by
      have hs_kc : Real.sinh (2 * ((1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2))) = 1 := by
        have hpos : 0 < 1 + Real.sqrt 2 := by positivity
        have hinv : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 := by
          refine inv_eq_of_mul_eq_one_right ?_
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [show 2 * ((1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)) = Real.log (1 + Real.sqrt 2) by ring,
          Real.sinh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]
        ring
      constructor
      · intro h
        have hsq1 : Real.sinh (2 * K) ^ 2 = 1 := by
          have := hprod; rw [h] at this; nlinarith
        have h1 : Real.sinh (2 * K) = 1 := by nlinarith
        have := Real.sinh_strictMono.injective (h1.trans hs_kc.symm)
        linarith
      · rintro rfl
        have h1 : Real.sinh (2 * kwDual ((1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2))) =
            Real.sinh (2 * ((1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2))) := by
          rw [sinh_two_kwDual (by linarith), hs_kc, inv_one]
        linarith [Real.sinh_strictMono.injective h1]
    exact ⟨hdual_pos, hprod, hinvol, hfp⟩
  · -- (5) Wilson–Fisher 1-loop RG 3-regime exact solution
    exact wilson_fisher_aux


/-! ## Section 3: Fekete's Subadditive Lemma, Renewal Inspection Paradox & Kingman Coalescent -/

/-- Kingman `n`-coalescent expected time to MRCA: `∑_{k=2}^n 2/(k(k-1))`. -/
noncomputable def kingmanTMRCA (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 2 n, (2 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))

/-- Kingman `n`-coalescent variance of `T_MRCA`: `∑_{k=2}^n 4/(k(k-1))²`. -/
noncomputable def kingmanVar (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 2 n, (4 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ^ 2

/-- Kingman `n`-coalescent expected total branch length: `∑_{k=2}^n k · 2/(k(k-1))`. -/
noncomputable def kingmanTotalBranch (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 2 n, (k : ℝ) * ((2 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)))

/-- Discrete geometric renewal expected count `m(0) = 0, m(t+1) = p + m(t)`. -/
def geomRenewalCount (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => p * (1 + geomRenewalCount p t) + (1 - p) * geomRenewalCount p t

/-- **Master Theorem 3 (`D54`)**: Fekete's Subadditive Lemma, Renewal Inspection Paradox,
and Kingman's `n`-Coalescent (`T_MRCA → 2`, `Var ≤ 4/3`, `L_n = 2 H_{n-1}`). -/
theorem fekete_renewal_and_kingman_coalescent.{u} {S : Type u} [Fintype S] :
    -- (1) Fekete's Subadditive Lemma
    (∀ (a : ℕ → ℝ) (L : ℝ),
      (∀ m n, 1 ≤ m → 1 ≤ n → a (m + n) ≤ a m + a n) →
      (∀ n, 1 ≤ n → L ≤ a n / (n : ℝ)) →
      Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop
        (nhds (sInf {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = a m / (m : ℝ)}))) ∧
    -- (2) Renewal Inspection Paradox & discrete geometric renewal count
    (∀ (p len : S → ℝ),
      (∀ s, 0 ≤ p s) → ∑ s, p s = 1 → (∀ s, 0 < len s) →
      let μ := ∑ s, p s * len s
      let V := ∑ s, p s * (len s - μ) ^ 2
      let pBias := fun s => p s * len s / μ
      0 < μ ∧
      (∀ s, 0 ≤ pBias s) ∧ ∑ s, pBias s = 1 ∧
      ∑ s, pBias s * len s = μ + V / μ ∧
      μ ≤ ∑ s, pBias s * len s ∧
      ((∑ s, pBias s * len s = μ) ↔ ∀ s, 0 < p s → len s = μ) ∧
      ∑ s, pBias s * (len s / 2) = μ / 2 + V / (2 * μ)) ∧
    (∀ (p : ℝ) (t : ℕ), geomRenewalCount p t = (t : ℝ) * p) ∧
    -- (3) Kingman's `n`-Coalescent exact closed forms & uniform variance bound
    (∀ n : ℕ, 1 ≤ n → kingmanTMRCA n = 2 * (1 - 1 / (n : ℝ))) ∧
    Tendsto kingmanTMRCA atTop (nhds 2) ∧
    (∀ n : ℕ, kingmanVar n ≤ 4 / 3) ∧
    (∀ n : ℕ, 1 ≤ n →
      kingmanTotalBranch n = 2 * ∑ j ∈ Finset.range (n - 1), (1 : ℝ) / ((j : ℝ) + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Fekete's Subadditive Lemma
    intro a L hsub hlb
    set A : Set ℝ := {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = a m / (m : ℝ)}
    have hA_ne : A.Nonempty := ⟨a 1 / ((1 : ℕ) : ℝ), 1, le_rfl, rfl⟩
    have hA_bdd : BddBelow A := ⟨L, by rintro _ ⟨m, hm, rfl⟩; exact hlb m hm⟩
    set α := sInf A
    have hmul_sub : ∀ m q : ℕ, 1 ≤ m → 1 ≤ q → a (q * m) ≤ (q : ℝ) * a m := fun m q hm hq => by
      induction q with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; simp
        · rw [Nat.succ_mul, Nat.cast_succ]
          have h1 := hsub (k * m) m (Nat.mul_pos (by omega) hm) hm
          linarith [ih (by omega)]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨m, hm, rfl⟩, hm_lt⟩ := exists_lt_of_csInf_lt hA_ne (show sInf A < sInf A + ε / 2 by linarith)
    let C : ℝ := Finset.sum (Finset.Ico 1 m) (fun r => max 0 (a r))
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun r _ => le_max_left _ _
    have hbound_r : ∀ r : ℕ, 1 ≤ r → r < m → a r ≤ C := fun r hr1 hrm => by
      have hmem : r ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨hr1, hrm⟩
      calc a r ≤ max 0 (a r) := le_max_right _ _
        _ ≤ C := Finset.single_le_sum (fun j _ => le_max_left _ _) hmem
    let B : ℝ := max 0 (|a m| + C)
    obtain ⟨N0, hN0⟩ := exists_nat_gt (B / (ε / 2))
    refine ⟨max m N0, fun n hn => ?_⟩
    have hn_pos : 1 ≤ n := le_trans hm (le_trans (le_max_left _ _) hn)
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hlow : α ≤ a n / (n : ℝ) := csInf_le hA_bdd ⟨n, hn_pos, rfl⟩
    set q := n / m
    set r := n % m
    have hqr : n = q * m + r := by rw [mul_comm]; exact (Nat.div_add_mod n m).symm
    have hq_pos : 1 ≤ q := Nat.div_pos (le_trans (le_max_left _ _) hn) hm
    have hr_lt : r < m := Nat.mod_lt n hm
    have ha_ub : a n ≤ (q : ℝ) * a m + C := by
      rw [hqr]
      by_cases hr0 : r = 0
      · rw [hr0, add_zero]; linarith [hmul_sub m q hm hq_pos]
      · have h1 := hsub (q * m) r (Nat.mul_pos hq_pos hm) (by omega)
        linarith [hmul_sub m q hm hq_pos, hbound_r r (by omega) hr_lt]
    have hdiv_ub : a n / (n : ℝ) ≤ a m / (m : ℝ) + B / (n : ℝ) := by
      have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hratio : (q : ℝ) * (m : ℝ) = (n : ℝ) - (r : ℝ) := by
        have : (n : ℝ) = (q : ℝ) * (m : ℝ) + (r : ℝ) := by exact_mod_cast hqr
        linarith
      have h1 : (q : ℝ) * a m / (n : ℝ) = a m / (m : ℝ) - (r : ℝ) / (n : ℝ) * (a m / (m : ℝ)) := by
        field_simp [hn_posR.ne', hm_posR.ne']; linear_combination a m * hratio
      have h2 : -(r : ℝ) / (n : ℝ) * (a m / (m : ℝ)) ≤ |a m| / (n : ℝ) := by
        have hrm : (r : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_posR).mpr (by exact_mod_cast hr_lt.le)
        calc -(r : ℝ) / (n : ℝ) * (a m / (m : ℝ))
            = ((r : ℝ) / (m : ℝ)) * (-a m) / (n : ℝ) := by ring
          _ ≤ ((r : ℝ) / (m : ℝ)) * |a m| / (n : ℝ) := by
                refine div_le_div_of_nonneg_right ?_ hn_posR.le
                exact mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
          _ ≤ 1 * |a m| / (n : ℝ) := by
                refine div_le_div_of_nonneg_right ?_ hn_posR.le
                exact mul_le_mul_of_nonneg_right hrm (abs_nonneg _)
          _ = |a m| / (n : ℝ) := by ring
      have h3 : (|a m| + C) / (n : ℝ) ≤ B / (n : ℝ) :=
        div_le_div_of_nonneg_right (le_max_right _ _) hn_posR.le
      calc a n / (n : ℝ) ≤ ((q : ℝ) * a m + C) / (n : ℝ) :=
            div_le_div_of_nonneg_right ha_ub hn_posR.le
        _ = (q : ℝ) * a m / (n : ℝ) + C / (n : ℝ) := by ring
        _ = a m / (m : ℝ) + (-(r : ℝ) / (n : ℝ) * (a m / (m : ℝ)) + C / (n : ℝ)) := by
              rw [h1]; ring
        _ ≤ a m / (m : ℝ) + (|a m| / (n : ℝ) + C / (n : ℝ)) := by linarith [h2]
        _ = a m / (m : ℝ) + (|a m| + C) / (n : ℝ) := by ring
        _ ≤ a m / (m : ℝ) + B / (n : ℝ) := by linarith [h3]
    have hB_lt : B / (n : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hn_posR]
      have hN : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hn)
      have := (div_lt_iff₀ (show 0 < ε / 2 by linarith)).mp hN0
      nlinarith
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
    linarith
  · -- (2a) Renewal Inspection Paradox
    intro p len hp hpsum hlen μ V pBias
    have hμ_pos : 0 < μ := by
      have hne : ∃ s : S, 0 < p s := by
        by_contra hall; push_neg at hall
        have h0 : ∑ s : S, p s = 0 := Finset.sum_eq_zero fun s _ => le_antisymm (hall s) (hp s)
        linarith
      obtain ⟨s0, hs0⟩ := hne
      calc 0 < p s0 * len s0 := mul_pos hs0 (hlen s0)
        _ ≤ ∑ s : S, p s * len s :=
            Finset.single_le_sum (fun s _ => mul_nonneg (hp s) (hlen s).le) (Finset.mem_univ s0)
    have hpb_nn : ∀ s, 0 ≤ pBias s := fun s => div_nonneg (mul_nonneg (hp s) (hlen s).le) hμ_pos.le
    have hpb_sum : ∑ s, pBias s = 1 := by
      dsimp only [pBias]; rw [← Finset.sum_div]; exact div_self hμ_pos.ne'
    have hV_eq : V = ∑ s, p s * len s ^ 2 - μ ^ 2 := by
      dsimp only [V]
      have : ∀ s : S, p s * (len s - μ) ^ 2 = p s * len s ^ 2 - 2 * μ * (p s * len s) + μ ^ 2 * p s :=
        fun s => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hpsum]
      dsimp only [μ]; ring
    have hE_bias : ∑ s, pBias s * len s = μ + V / μ := by
      have : ∑ s, pBias s * len s = (∑ s, p s * len s ^ 2) / μ := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s _ => by dsimp only [pBias]; ring
      rw [this, hV_eq]; field_simp [hμ_pos.ne']; ring
    have hV_nn : 0 ≤ V := Finset.sum_nonneg fun s _ => mul_nonneg (hp s) (sq_nonneg _)
    have hparadox : μ ≤ ∑ s, pBias s * len s := by rw [hE_bias]; linarith [div_nonneg hV_nn hμ_pos.le]
    have heq_iff : (∑ s, pBias s * len s = μ) ↔ ∀ s, 0 < p s → len s = μ := by
      rw [hE_bias]
      constructor
      · intro h s hs
        have hV0 : V = 0 := by
          have : V / μ = 0 := by linarith
          exact (div_eq_zero_iff.mp this).resolve_right hμ_pos.ne'
        have ht0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun w _ => mul_nonneg (hp w) (sq_nonneg _))).mp hV0 s (Finset.mem_univ s)
        have hsq0 : (len s - μ) ^ 2 = 0 := (mul_eq_zero.mp ht0).resolve_left hs.ne'
        linarith [sq_eq_zero_iff.mp hsq0]
      · intro hall
        have hV0 : V = 0 := Finset.sum_eq_zero fun s _ => by
          by_cases hs : p s = 0
          · simp [hs]
          · rw [hall s (lt_of_le_of_ne (hp s) (Ne.symm hs))]; ring
        rw [hV0, zero_div, add_zero]
    have hres : ∑ s, pBias s * (len s / 2) = μ / 2 + V / (2 * μ) := by
      rw [show (∑ s, pBias s * (len s / 2)) = (∑ s, pBias s * len s) / 2 by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring, hE_bias]; ring
    exact ⟨hμ_pos, hpb_nn, hpb_sum, hE_bias, hparadox, heq_iff, hres⟩
  · -- (2b) Geometric renewal count
    intro p t; induction t with
    | zero => simp [geomRenewalCount]
    | succ k ih => simp only [geomRenewalCount, ih, Nat.cast_succ]; ring
  · -- (3a) Kingman `T_MRCA` telescoping
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp [kingmanTMRCA]
      · have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [kingmanTMRCA, hIcc, Finset.sum_insert (by simp), ← kingmanTMRCA, ih (by omega)]
        have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm1R : (0 : ℝ) < ((m : ℝ) + 1) := by positivity
        push_cast; field_simp [hmR.ne', hm1R.ne']; ring
  · -- (3b) `kingmanTMRCA → 2`
    have hrew : ∀ᶠ n : ℕ in atTop, kingmanTMRCA n = 2 * (1 - 1 / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; simp [kingmanTMRCA]
        · have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [kingmanTMRCA, hIcc, Finset.sum_insert (by simp), ← kingmanTMRCA, ih (by omega)]
          have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          push_cast; field_simp [hmR.ne', (show (m : ℝ) + 1 ≠ 0 by positivity)]; ring
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul (2 : ℝ)
  · -- (3c) Kingman variance `≤ 4/3`
    intro n
    have htail : ∀ m : ℕ, 2 ≤ m →
        ∑ k ∈ Finset.Icc 3 m, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ^ 2 ≤
        (1 / 6 : ℝ) * ((1 / 2 : ℝ) - 1 / (m : ℝ)) := fun m hm => by
      induction m with
      | zero => omega
      | succ r ih =>
        by_cases hr : r = 1
        · subst hr; simp
        · have hIcc : Finset.Icc 3 (r + 1) = insert (r + 1) (Finset.Icc 3 r) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
          have hstep : (1 : ℝ) / (((r : ℝ) + 1) * (r : ℝ)) ^ 2 ≤
              (1 / 6 : ℝ) * (1 / (r : ℝ) - 1 / ((r : ℝ) + 1)) := by
            have h6 : (6 : ℝ) ≤ ((r : ℝ) + 1) * (r : ℝ) := by nlinarith
            have hrew : (1 : ℝ) / (r : ℝ) - 1 / ((r : ℝ) + 1) = 1 / (((r : ℝ) + 1) * (r : ℝ)) := by
              field_simp [show (r : ℝ) ≠ 0 by linarith, show (r : ℝ) + 1 ≠ 0 by linarith]; ring
            rw [hrew, one_div_mul_one_div]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          push_cast at hstep ⊢
          rw [show (r : ℝ) + 1 - 1 = (r : ℝ) by ring]
          linarith [ih (by omega)]
    by_cases hn2 : n < 2
    · have hempty : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
      rw [kingmanVar, hempty, Finset.sum_empty]; norm_num
    · have hsplit : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [kingmanVar, hsplit, Finset.sum_insert (by simp)]
      have hfactor : ∑ k ∈ Finset.Icc 3 n, (4 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ^ 2 =
          4 * ∑ k ∈ Finset.Icc 3 n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hfactor]
      have h1 : (4 : ℝ) / (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) ^ 2 = 1 := by norm_num
      have hpos_n : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
      linarith [htail n (by omega)]
  · -- (3d) Kingman total branch length `= 2 H_{n-1}`
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp [kingmanTotalBranch]
      · have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [kingmanTotalBranch, hIcc, Finset.sum_insert (by simp), ← kingmanTotalBranch, ih (by omega),
          show m + 1 - 1 = (m - 1) + 1 by omega, Finset.sum_range_succ,
          show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by
            rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring]
        have hm1R : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
        rw [hsub]; field_simp [hm1R, Nat.cast_ne_zero.mpr hm]; ring

/-! ## Section 4: Kosterlitz–Thouless (BKT) Hyperbolic RG & Lotka–Volterra Competition -/

/-- Exact `2 × 2` Jacobian of 2-species Lotka–Volterra competition. -/
def lvCompJac (r1 r2 α β x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![r1 * (1 - 2 * x - α * y), -r1 * α * x],
    ![-r2 * β * y, r2 * (1 - 2 * y - β * x)]]

private lemma lv_coex_lyapunov_aux (r1 r2 α β : ℝ) (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hα : 0 < α) (hβ : 0 < β) (hα1 : α < 1) (hβ1 : β < 1) :
    let xStar := (1 - α) / (1 - α * β)
    let yStar := (1 - β) / (1 - α * β)
    0 < xStar ∧ 0 < yStar ∧
    (lvCompJac r1 r2 α β xStar yStar).trace < 0 ∧
    0 < (lvCompJac r1 r2 α β xStar yStar).det ∧
    ∀ (x y : ℝ → ℝ) (t : ℝ), 0 < x t → 0 < y t →
      HasDerivAt x (r1 * x t * (1 - x t - α * y t)) t →
      HasDerivAt y (r2 * y t * (1 - y t - β * x t)) t →
      let V := fun s =>
        (β / r1) * (x s - xStar - xStar * Real.log (x s / xStar)) +
        (α / r2) * (y s - yStar - yStar * Real.log (y s / yStar))
      0 ≤ V t ∧ (V t = 0 ↔ x t = xStar ∧ y t = yStar) ∧
      HasDerivAt V
        (-(β * (x t - xStar) ^ 2 + 2 * α * β * (x t - xStar) * (y t - yStar) +
          α * (y t - yStar) ^ 2)) t ∧
      (β * (x t - xStar) ^ 2 + 2 * α * β * (x t - xStar) * (y t - yStar) +
        α * (y t - yStar) ^ 2) ≥
        (1 - Real.sqrt (α * β)) * (β * (x t - xStar) ^ 2 + α * (y t - yStar) ^ 2) := by
  intro xStar yStar
  have hden : 0 < 1 - α * β := by nlinarith
  have hxs : 0 < xStar := div_pos (by linarith) hden
  have hys : 0 < yStar := div_pos (by linarith) hden
  have hfx : 1 - xStar - α * yStar = 0 := by dsimp only [xStar, yStar]; field_simp [hden.ne']; ring
  have hfy : 1 - yStar - β * xStar = 0 := by
    dsimp only [xStar, yStar]; field_simp [show 1 - β * α ≠ 0 by linarith, hden.ne']; ring
  have htri : (lvCompJac r1 r2 α β xStar yStar).trace = -(r1 * xStar + r2 * yStar) := by
    simp [lvCompJac, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hx' : 1 - 2 * xStar - α * yStar = -xStar := by linarith
    have hy' : 1 - 2 * yStar - β * xStar = -yStar := by linarith
    rw [hx', hy']; ring
  have hdeti : (lvCompJac r1 r2 α β xStar yStar).det = r1 * r2 * xStar * yStar * (1 - α * β) := by
    simp [lvCompJac, Matrix.det_fin_two]
    have hx' : 1 - 2 * xStar - α * yStar = -xStar := by linarith
    have hy' : 1 - 2 * yStar - β * xStar = -yStar := by linarith
    rw [hx', hy']; ring
  refine ⟨hxs, hys, by rw [htri]; nlinarith, by rw [hdeti]; positivity, ?_⟩
  intro x y t hx hy hdx hdy V
  have hkl : ∀ z c : ℝ, 0 < z → 0 < c →
      0 ≤ z - c - c * Real.log (z / c) ∧ (z - c - c * Real.log (z / c) = 0 ↔ z = c) :=
    fun z c hz hc => by
      have hlog : Real.log (z / c) ≤ z / c - 1 := Real.log_le_sub_one_of_pos (div_pos hz hc)
      have hnn : 0 ≤ z - c - c * Real.log (z / c) := by
        have := mul_le_mul_of_nonneg_left hlog hc.le
        have : c * (z / c - 1) = z - c := by field_simp [hc.ne']
        linarith
      refine ⟨hnn, ⟨fun h0 => ?_, fun heq => by subst heq; simp [div_self hc.ne']⟩⟩
      by_contra hne
      have hne1 : z / c - 1 ≠ 0 := fun h => hne ((div_eq_one_iff_eq hc.ne').mp (by linarith))
      have hlt := Real.add_one_lt_exp hne1
      have hlog_lt : Real.log (z / c) < z / c - 1 := by
        calc Real.log (z / c) < Real.log (Real.exp (z / c - 1)) :=
              Real.log_lt_log (div_pos hz hc) (by linarith)
          _ = z / c - 1 := Real.log_exp _
      have := mul_lt_mul_of_pos_left hlog_lt hc
      have : c * (z / c - 1) = z - c := by field_simp [hc.ne']
      linarith
  have hkx := hkl (x t) xStar hx hxs
  have hky := hkl (y t) yStar hy hys
  have hV_nn : 0 ≤ V t :=
    add_nonneg (mul_nonneg (div_nonneg hβ.le hr1.le) hkx.1)
      (mul_nonneg (div_nonneg hα.le hr2.le) hky.1)
  have hV_eq : V t = 0 ↔ x t = xStar ∧ y t = yStar := by
    constructor
    · intro h0
      have hx0 : x t - xStar - xStar * Real.log (x t / xStar) = 0 := by
        nlinarith [hkx.1, hky.1, div_pos hβ hr1, div_pos hα hr2]
      have hy0 : y t - yStar - yStar * Real.log (y t / yStar) = 0 := by
        nlinarith [hkx.1, hky.1, div_pos hβ hr1, div_pos hα hr2]
      exact ⟨hkx.2.mp hx0, hky.2.mp hy0⟩
    · rintro ⟨hx', hy'⟩; dsimp only [V]; rw [hkx.2.mpr hx', hky.2.mpr hy']; ring
  have hlogx : HasDerivAt (fun s => Real.log (x s / xStar))
      ((r1 * x t * (1 - x t - α * y t)) / x t) t := by
    have := (Real.hasDerivAt_log (div_pos hx hxs).ne').comp t (hdx.div_const xStar)
    convert this using 1; field_simp [hx.ne', hxs.ne']
  have hlogy : HasDerivAt (fun s => Real.log (y s / yStar))
      ((r2 * y t * (1 - y t - β * x t)) / y t) t := by
    have := (Real.hasDerivAt_log (div_pos hy hys).ne').comp t (hdy.div_const yStar)
    convert this using 1; field_simp [hy.ne', hys.ne']
  have hV' : HasDerivAt V
      (-(β * (x t - xStar) ^ 2 + 2 * α * β * (x t - xStar) * (y t - yStar) +
        α * (y t - yStar) ^ 2)) t := by
    have h1 := ((hdx.sub_const xStar).sub (hlogx.const_mul xStar)).const_mul (β / r1)
    have h2 := ((hdy.sub_const yStar).sub (hlogy.const_mul yStar)).const_mul (α / r2)
    convert h1.add h2 using 1
    have hrx : 1 - x t - α * y t = -(x t - xStar) - α * (y t - yStar) := by linarith [hfx]
    have hry : 1 - y t - β * x t = -(y t - yStar) - β * (x t - xStar) := by linarith [hfy]
    rw [hrx, hry]; field_simp [hr1.ne', hr2.ne', hx.ne', hy.ne']; ring
  have hcoerc : β * (x t - xStar) ^ 2 + 2 * α * β * (x t - xStar) * (y t - yStar) +
      α * (y t - yStar) ^ 2 ≥
      (1 - Real.sqrt (α * β)) * (β * (x t - xStar) ^ 2 + α * (y t - yStar) ^ 2) := by
    set dx := x t - xStar
    set dy := y t - yStar
    have hsq : Real.sqrt (α * β) * (Real.sqrt β * dx + Real.sqrt α * dy) ^ 2 =
        Real.sqrt (α * β) * (β * dx ^ 2 + α * dy ^ 2) + 2 * α * β * dx * dy := by
      have h1 : Real.sqrt β * Real.sqrt α = Real.sqrt (α * β) := by
        rw [← Real.sqrt_mul hβ.le, mul_comm]
      have h2 : (Real.sqrt β * dx + Real.sqrt α * dy) ^ 2 =
          β * dx ^ 2 + 2 * Real.sqrt (α * β) * dx * dy + α * dy ^ 2 := by
        calc (Real.sqrt β * dx + Real.sqrt α * dy) ^ 2
            = Real.sqrt β ^ 2 * dx ^ 2 + 2 * (Real.sqrt β * Real.sqrt α) * dx * dy +
              Real.sqrt α ^ 2 * dy ^ 2 := by ring
          _ = β * dx ^ 2 + 2 * Real.sqrt (α * β) * dx * dy + α * dy ^ 2 := by
              rw [Real.sq_sqrt hβ.le, Real.sq_sqrt hα.le, h1]
      rw [h2]
      linear_combination 2 * dx * dy * Real.sq_sqrt (mul_nonneg hα.le hβ.le)
    have hnn : 0 ≤ Real.sqrt (α * β) * (Real.sqrt β * dx + Real.sqrt α * dy) ^ 2 := by positivity
    linarith [hsq, hnn]
  exact ⟨hV_nn, hV_eq, hV', hcoerc⟩

/-- **Master Theorem 4 (`D54`)**: Complete exact 3-regime analytic solution of the
Kosterlitz–Thouless (BKT) hyperbolic RG flow and complete 4-regime phase diagram of 2-species
Lotka–Volterra competition (Goh–Volterra global coexistence Lyapunov, bistable saddle, and
unconditional global competitive exclusion!). -/
theorem bkt_rg_and_lotka_volterra_competition :
    -- (1) BKT hyperbolic RG flow `x' = -A y², y' = -x y` (`A > 0`)
    (∀ (A : ℝ) (x y : ℝ → ℝ),
      (∀ ℓ, HasDerivAt x (-A * y ℓ ^ 2) ℓ) → (∀ ℓ, HasDerivAt y (-x ℓ * y ℓ) ℓ) →
      ∀ ℓ, x ℓ ^ 2 - A * y ℓ ^ 2 = x 0 ^ 2 - A * y 0 ^ 2) ∧
    -- (1a) Superfluid fixed-line phase (`x² - A y² = a² > 0`): `x → a`, `y → 0`
    (∀ A a c : ℝ, 0 < A → 0 < a → 0 < c →
      let x : ℝ → ℝ := fun ℓ => a * Real.cosh (a * ℓ + c) / Real.sinh (a * ℓ + c)
      let y : ℝ → ℝ := fun ℓ => (a / Real.sqrt A) / Real.sinh (a * ℓ + c)
      (∀ ℓ ≥ 0,
        0 < y ℓ ∧ x ℓ ^ 2 - A * y ℓ ^ 2 = a ^ 2 ∧
        HasDerivAt x (-A * y ℓ ^ 2) ℓ ∧ HasDerivAt y (-x ℓ * y ℓ) ℓ) ∧
      Tendsto x atTop (nhds a) ∧ Tendsto y atTop (nhds 0)) ∧
    -- (1b) Marginal BKT separatrix (`x² - A y² = 0`): `Θ(1/ℓ)` decay to `(0, 0)`
    (∀ A x0 : ℝ, 0 < A → 0 < x0 →
      let x : ℝ → ℝ := fun ℓ => x0 / (1 + x0 * ℓ)
      let y : ℝ → ℝ := fun ℓ => (x0 / Real.sqrt A) / (1 + x0 * ℓ)
      (∀ ℓ ≥ 0,
        x ℓ ^ 2 - A * y ℓ ^ 2 = 0 ∧
        HasDerivAt x (-A * y ℓ ^ 2) ℓ ∧ HasDerivAt y (-x ℓ * y ℓ) ℓ) ∧
      Tendsto x atTop (nhds 0) ∧ Tendsto y atTop (nhds 0)) ∧
    -- (1c) Disordered vortex-plasma phase (`x² - A y² = -b² < 0`): finite-scale blowup!
    (∀ A b θ0 : ℝ, 0 < A → 0 < b → 0 < θ0 → θ0 < Real.pi →
      let x : ℝ → ℝ := fun ℓ => b * Real.cos (b * ℓ + θ0) / Real.sin (b * ℓ + θ0)
      let y : ℝ → ℝ := fun ℓ => (b / Real.sqrt A) / Real.sin (b * ℓ + θ0)
      let ℓStar := (Real.pi - θ0) / b
      (∀ ℓ, 0 ≤ ℓ → ℓ < ℓStar →
        0 < y ℓ ∧ x ℓ ^ 2 - A * y ℓ ^ 2 = -b ^ 2 ∧
        HasDerivAt x (-A * y ℓ ^ 2) ℓ ∧ HasDerivAt y (-x ℓ * y ℓ) ℓ) ∧
      Tendsto y (nhdsWithin ℓStar (Set.Iio ℓStar)) atTop) ∧
    -- (2) 2-Species Lotka–Volterra Competition exact phase diagram
    (∀ r1 r2 α β : ℝ, 0 < r1 → 0 < r2 → 0 < α → 0 < β →
      (lvCompJac r1 r2 α β 0 0).trace = r1 + r2 ∧
      (lvCompJac r1 r2 α β 0 0).det = r1 * r2 ∧
      (lvCompJac r1 r2 α β 1 0).det = r1 * r2 * (β - 1) ∧
      (lvCompJac r1 r2 α β 0 1).det = r1 * r2 * (α - 1) ∧
      -- Coexistence (`α < 1 ∧ β < 1`): stable interior + global Goh–Volterra Lyapunov!
      (α < 1 → β < 1 →
        let xStar := (1 - α) / (1 - α * β)
        let yStar := (1 - β) / (1 - α * β)
        0 < xStar ∧ 0 < yStar ∧
        (lvCompJac r1 r2 α β xStar yStar).trace < 0 ∧
        0 < (lvCompJac r1 r2 α β xStar yStar).det ∧
        ∀ (x y : ℝ → ℝ) (t : ℝ), 0 < x t → 0 < y t →
          HasDerivAt x (r1 * x t * (1 - x t - α * y t)) t →
          HasDerivAt y (r2 * y t * (1 - y t - β * x t)) t →
          let V := fun s =>
            (β / r1) * (x s - xStar - xStar * Real.log (x s / xStar)) +
            (α / r2) * (y s - yStar - yStar * Real.log (y s / yStar))
          0 ≤ V t ∧ (V t = 0 ↔ x t = xStar ∧ y t = yStar) ∧
          HasDerivAt V
            (-(β * (x t - xStar) ^ 2 + 2 * α * β * (x t - xStar) * (y t - yStar) +
              α * (y t - yStar) ^ 2)) t ∧
          (β * (x t - xStar) ^ 2 + 2 * α * β * (x t - xStar) * (y t - yStar) +
            α * (y t - yStar) ^ 2) ≥
            (1 - Real.sqrt (α * β)) * (β * (x t - xStar) ^ 2 + α * (y t - yStar) ^ 2)) ∧
      -- Bistability (`α > 1 ∧ β > 1`): interior saddle + both boundary equilibria stable!
      (1 < α → 1 < β →
        let xStar := (1 - α) / (1 - α * β)
        let yStar := (1 - β) / (1 - α * β)
        0 < xStar ∧ 0 < yStar ∧
        (lvCompJac r1 r2 α β xStar yStar).det < 0 ∧
        (lvCompJac r1 r2 α β 1 0).trace < 0 ∧ 0 < (lvCompJac r1 r2 α β 1 0).det ∧
        (lvCompJac r1 r2 α β 0 1).trace < 0 ∧ 0 < (lvCompJac r1 r2 α β 0 1).det) ∧
      -- Global competitive dominance (`α < 1 ∧ β > 1`): exponential exclusion `y / x^γ → 0`!
      (α < 1 → 1 < β →
        (lvCompJac r1 r2 α β 1 0).trace < 0 ∧ 0 < (lvCompJac r1 r2 α β 1 0).det ∧
        (lvCompJac r1 r2 α β 0 1).det < 0 ∧
        ∃ γ κ : ℝ, 0 < γ ∧ 0 < κ ∧
          ∀ (x y : ℝ → ℝ) (t : ℝ), 0 < x t → 0 < y t →
            HasDerivAt x (r1 * x t * (1 - x t - α * y t)) t →
            HasDerivAt y (r2 * y t * (1 - y t - β * x t)) t →
            HasDerivAt (fun s => Real.log (y s) - γ * Real.log (x s))
              ((r2 * (1 - y t - β * x t)) - γ * (r1 * (1 - x t - α * y t))) t ∧
            (r2 * (1 - y t - β * x t)) - γ * (r1 * (1 - x t - α * y t)) ≤ -κ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) BKT hyperbolic invariant
    intro A x y hx hy ℓ
    have hderiv0 : ∀ s, HasDerivAt (fun u => x u ^ 2 - A * y u ^ 2) 0 s := fun s => by
      have h1 := ((hx s).pow 2).sub (((hy s).pow 2).const_mul A)
      convert h1 using 1; ring
    exact is_const_of_deriv_eq_zero (fun s => (hderiv0 s).differentiableAt)
      (fun s => (hderiv0 s).deriv) ℓ 0
  · -- (1a) Superfluid fixed-line phase
    intro A a c hA ha hc x y
    have hsqrtA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
    have hsinh_pos : ∀ ℓ ≥ 0, 0 < Real.sinh (a * ℓ + c) := fun ℓ hℓ =>
      Real.sinh_pos_iff.mpr (by nlinarith)
    refine ⟨fun ℓ hℓ => ?_, ?_, ?_⟩
    · have hs := hsinh_pos ℓ hℓ
      have hch := Real.cosh_sq_sub_sinh_sq (a * ℓ + c)
      have hs2 : Real.sinh (a * ℓ + c) ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
      have hinv : x ℓ ^ 2 - A * y ℓ ^ 2 = a ^ 2 := by
        dsimp only [x, y]
        rw [div_pow, div_pow, div_pow, Real.sq_sqrt hA.le]
        rw [show A * (a ^ 2 / A / Real.sinh (a * ℓ + c) ^ 2) = a ^ 2 / Real.sinh (a * ℓ + c) ^ 2 by
          field_simp [hA.ne', hs2]]
        rw [show (a * Real.cosh (a * ℓ + c)) ^ 2 / Real.sinh (a * ℓ + c) ^ 2 -
            a ^ 2 / Real.sinh (a * ℓ + c) ^ 2 =
            a ^ 2 * (Real.cosh (a * ℓ + c) ^ 2 - 1) / Real.sinh (a * ℓ + c) ^ 2 by ring]
        rw [show Real.cosh (a * ℓ + c) ^ 2 - 1 = Real.sinh (a * ℓ + c) ^ 2 by linarith [hch]]
        field_simp [hs2]
      have harg : HasDerivAt (fun u => a * u + c) a ℓ := by
        simpa using ((hasDerivAt_id ℓ).const_mul a).add_const c
      have hx' : HasDerivAt x (-A * y ℓ ^ 2) ℓ := by
        have h := ((Real.hasDerivAt_cosh _).comp ℓ harg).const_mul a |>.div
          ((Real.hasDerivAt_sinh _).comp ℓ harg) hs.ne'
        refine h.congr_deriv ?_
        dsimp only [y, Function.comp_def]
        rw [div_pow, div_pow, Real.sq_sqrt hA.le]
        rw [show -A * (a ^ 2 / A / Real.sinh (a * ℓ + c) ^ 2) = -a ^ 2 / Real.sinh (a * ℓ + c) ^ 2 by
          field_simp [hA.ne', hs2]]
        rw [show (a * (Real.sinh (a * ℓ + c) * a) * Real.sinh (a * ℓ + c) -
            a * Real.cosh (a * ℓ + c) * (Real.cosh (a * ℓ + c) * a)) / Real.sinh (a * ℓ + c) ^ 2 =
            -a ^ 2 * (Real.cosh (a * ℓ + c) ^ 2 - Real.sinh (a * ℓ + c) ^ 2) / Real.sinh (a * ℓ + c) ^ 2 by ring]
        rw [hch]; ring
      have hy' : HasDerivAt y (-x ℓ * y ℓ) ℓ := by
        have h := (hasDerivAt_const ℓ (a / Real.sqrt A)).div
          ((Real.hasDerivAt_sinh _).comp ℓ harg) hs.ne'
        refine h.congr_deriv ?_
        dsimp only [x, y, Function.comp_def]
        field_simp [hs.ne', hsqrtA.ne']
        ring
      exact ⟨div_pos (div_pos ha hsqrtA) hs, hinv, hx', hy'⟩
    · -- `x ℓ → a` as `ℓ → +∞`
      have heq_fn : ∀ᶠ ℓ in atTop,
          x ℓ = a * ((1 + Real.exp (-2 * (a * ℓ + c))) / (1 - Real.exp (-2 * (a * ℓ + c)))) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with ℓ hℓ
        dsimp only [x]; rw [Real.cosh_eq, Real.sinh_eq]
        set z := a * ℓ + c
        have hz_pos : 0 < z := by nlinarith
        have hm : Real.exp z * Real.exp (-2 * z) = Real.exp (-z) := by rw [← Real.exp_add]; congr 1; ring
        rw [mul_div_assoc, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
          show (1 + Real.exp (-2 * z)) / (1 - Real.exp (-2 * z)) =
            (Real.exp z * (1 + Real.exp (-2 * z))) / (Real.exp z * (1 - Real.exp (-2 * z))) by
              rw [mul_div_mul_left _ _ (Real.exp_pos z).ne'],
          mul_add, mul_sub, mul_one, hm]
      have hexp0 : Tendsto (fun ℓ : ℝ => Real.exp (-2 * (a * ℓ + c))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_atBot_add_const_right _ (-2 * c)
            (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * a < 0))).congr
            (fun ℓ => by dsimp only [id]; ring))
      refine Tendsto.congr' (heq_fn.mono fun _ h => h.symm) ?_
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hexp0).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0) (by norm_num)).const_mul a
    · -- `y ℓ → 0`
      have harg_top : Tendsto (fun ℓ : ℝ => a * ℓ + c) atTop atTop :=
        tendsto_atTop_add_const_right _ c (tendsto_id.const_mul_atTop ha)
      have hlow : Tendsto (fun ℓ : ℝ => (1 / 2 : ℝ) * (Real.exp (a * ℓ + c) - 1)) atTop atTop :=
        (tendsto_atTop_add_const_right _ (-1) (Real.tendsto_exp_atTop.comp harg_top)).const_mul_atTop
          (by norm_num : (0 : ℝ) < 1 / 2)
      have hsinh_top : Tendsto (fun ℓ : ℝ => Real.sinh (a * ℓ + c)) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ hlow
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with ℓ hℓ
        have hle1 : Real.exp (-(a * ℓ + c)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        rw [Real.sinh_eq]; linarith
      exact tendsto_const_nhds.div_atTop hsinh_top
  · -- (1b) Marginal BKT separatrix
    intro A x0 hA hx0 x y
    have hsqrtA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
    refine ⟨fun ℓ hℓ => ?_, ?_, ?_⟩
    · have hd : 0 < 1 + x0 * ℓ := by positivity
      have hden : HasDerivAt (fun u => 1 + x0 * u) x0 ℓ := by
        simpa using ((hasDerivAt_id ℓ).const_mul x0).const_add 1
      refine ⟨by dsimp only [x, y]; field_simp [hd.ne', hsqrtA.ne']; rw [Real.sq_sqrt hA.le]; ring, ?_, ?_⟩
      · convert (hasDerivAt_const ℓ x0).div hden hd.ne' using 1
        dsimp only [y]; field_simp [hd.ne', hsqrtA.ne']; rw [Real.sq_sqrt hA.le]; ring
      · convert (hasDerivAt_const ℓ (x0 / Real.sqrt A)).div hden hd.ne' using 1
        dsimp only [x, y]; field_simp [hd.ne', hsqrtA.ne']; ring
    · exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop hx0))
    · exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop hx0))
  · -- (1c) Disordered vortex-plasma finite-scale blowup
    intro A b θ0 hA hb hθ0 hθpi x y ℓStar
    have hsqrtA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
    refine ⟨fun ℓ hℓ0 hℓlt => ?_, ?_⟩
    · have harg_pos : 0 < b * ℓ + θ0 := by nlinarith
      have harg_lt : b * ℓ + θ0 < Real.pi := by
        have := (lt_div_iff₀ hb).mp hℓlt; linarith
      have hs : 0 < Real.sin (b * ℓ + θ0) := Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
      have hcs : Real.sin (b * ℓ + θ0) ^ 2 + Real.cos (b * ℓ + θ0) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      have hs2 : Real.sin (b * ℓ + θ0) ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
      have hinv : x ℓ ^ 2 - A * y ℓ ^ 2 = -b ^ 2 := by
        dsimp only [x, y]
        rw [div_pow, div_pow, div_pow, Real.sq_sqrt hA.le]
        rw [show A * (b ^ 2 / A / Real.sin (b * ℓ + θ0) ^ 2) = b ^ 2 / Real.sin (b * ℓ + θ0) ^ 2 by
          field_simp [hA.ne', hs2]]
        rw [show (b * Real.cos (b * ℓ + θ0)) ^ 2 / Real.sin (b * ℓ + θ0) ^ 2 -
            b ^ 2 / Real.sin (b * ℓ + θ0) ^ 2 =
            b ^ 2 * (Real.cos (b * ℓ + θ0) ^ 2 - 1) / Real.sin (b * ℓ + θ0) ^ 2 by ring]
        rw [show Real.cos (b * ℓ + θ0) ^ 2 - 1 = -Real.sin (b * ℓ + θ0) ^ 2 by linarith [hcs]]
        field_simp [hs2]
      have harg : HasDerivAt (fun u => b * u + θ0) b ℓ := by
        simpa using ((hasDerivAt_id ℓ).const_mul b).add_const θ0
      have hx' : HasDerivAt x (-A * y ℓ ^ 2) ℓ := by
        have h := ((Real.hasDerivAt_cos _).comp ℓ harg).const_mul b |>.div
          ((Real.hasDerivAt_sin _).comp ℓ harg) hs.ne'
        refine h.congr_deriv ?_
        dsimp only [y, Function.comp_def]
        rw [div_pow, div_pow, Real.sq_sqrt hA.le]
        rw [show -A * (b ^ 2 / A / Real.sin (b * ℓ + θ0) ^ 2) = -b ^ 2 / Real.sin (b * ℓ + θ0) ^ 2 by
          field_simp [hA.ne', hs2]]
        rw [show (b * (-Real.sin (b * ℓ + θ0) * b) * Real.sin (b * ℓ + θ0) -
            b * Real.cos (b * ℓ + θ0) * (Real.cos (b * ℓ + θ0) * b)) / Real.sin (b * ℓ + θ0) ^ 2 =
            -b ^ 2 * (Real.sin (b * ℓ + θ0) ^ 2 + Real.cos (b * ℓ + θ0) ^ 2) / Real.sin (b * ℓ + θ0) ^ 2 by ring]
        rw [hcs]; ring
      have hy' : HasDerivAt y (-x ℓ * y ℓ) ℓ := by
        have h := (hasDerivAt_const ℓ (b / Real.sqrt A)).div
          ((Real.hasDerivAt_sin _).comp ℓ harg) hs.ne'
        refine h.congr_deriv ?_
        dsimp only [x, y, Function.comp_def]
        field_simp [hs.ne', hsqrtA.ne']
        ring
      exact ⟨div_pos (div_pos hb hsqrtA) hs, hinv, hx', hy'⟩
    · -- `y ℓ → +∞` as `ℓ → ℓStar⁻`
      have hsin_end : Real.sin (b * ℓStar + θ0) = 0 := by
        have : b * ℓStar + θ0 = Real.pi := by dsimp only [ℓStar]; field_simp [hb.ne']; ring
        rw [this, Real.sin_pi]
      have hsin_cont : Continuous (fun ℓ : ℝ => Real.sin (b * ℓ + θ0)) :=
        Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const)
      have hsin_pos_nhds : ∀ᶠ ℓ in nhdsWithin ℓStar (Set.Iio ℓStar), 0 < Real.sin (b * ℓ + θ0) := by
        have hmem : Set.Ioo 0 ℓStar ∈ nhdsWithin ℓStar (Set.Iio ℓStar) :=
          Ioo_mem_nhdsLT (div_pos (by linarith) hb)
        filter_upwards [hmem] with ℓ hℓ
        exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hℓ.1])
          (by have := (lt_div_iff₀ hb).mp hℓ.2; linarith)
      have hsin_nhds0 : Tendsto (fun ℓ : ℝ => Real.sin (b * ℓ + θ0))
          (nhdsWithin ℓStar (Set.Iio ℓStar)) (nhdsWithin 0 (Set.Ioi 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hsin_end ▸ hsin_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          hsin_pos_nhds
      have hinv_top : Tendsto (fun ℓ : ℝ => (Real.sin (b * ℓ + θ0))⁻¹)
          (nhdsWithin ℓStar (Set.Iio ℓStar)) atTop :=
        tendsto_inv_nhdsGT_zero.comp hsin_nhds0
      exact (hinv_top.const_mul_atTop (div_pos hb hsqrtA)).congr fun ℓ => by
        dsimp only [y]; ring
  · -- (2) 2-Species Lotka–Volterra Competition
    intro r1 r2 α β hr1 hr2 hα hβ
    have htr0 : (lvCompJac r1 r2 α β 0 0).trace = r1 + r2 := by
      simp [lvCompJac, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hdet0 : (lvCompJac r1 r2 α β 0 0).det = r1 * r2 := by
      simp [lvCompJac, Matrix.det_fin_two]
    have hdet10 : (lvCompJac r1 r2 α β 1 0).det = r1 * r2 * (β - 1) := by
      simp [lvCompJac, Matrix.det_fin_two]; ring
    have hdet01 : (lvCompJac r1 r2 α β 0 1).det = r1 * r2 * (α - 1) := by
      simp [lvCompJac, Matrix.det_fin_two]; ring
    have htr10 : (lvCompJac r1 r2 α β 1 0).trace = -r1 + r2 * (1 - β) := by
      simp [lvCompJac, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
    have htr01 : (lvCompJac r1 r2 α β 0 1).trace = r1 * (1 - α) - r2 := by
      simp [lvCompJac, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
    have hdet_int : ∀ xStar yStar : ℝ,
        1 - xStar - α * yStar = 0 → 1 - yStar - β * xStar = 0 →
        (lvCompJac r1 r2 α β xStar yStar).trace = -(r1 * xStar + r2 * yStar) ∧
        (lvCompJac r1 r2 α β xStar yStar).det = r1 * r2 * xStar * yStar * (1 - α * β) := by
      intro xStar yStar h1 h2
      constructor
      · simp [lvCompJac, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
        have hx' : 1 - 2 * xStar - α * yStar = -xStar := by linarith
        have hy' : 1 - 2 * yStar - β * xStar = -yStar := by linarith
        rw [hx', hy']; ring
      · simp [lvCompJac, Matrix.det_fin_two]
        have hx' : 1 - 2 * xStar - α * yStar = -xStar := by linarith
        have hy' : 1 - 2 * yStar - β * xStar = -yStar := by linarith
        rw [hx', hy']; ring
    refine ⟨htr0, hdet0, hdet10, hdet01, ?_, ?_, ?_⟩
    · -- Coexistence (`α < 1 ∧ β < 1`)
      intro hα1 hβ1; exact lv_coex_lyapunov_aux r1 r2 α β hr1 hr2 hα hβ hα1 hβ1
    · -- Bistability (`α > 1 ∧ β > 1`)
      intro hα1 hβ1 xStar yStar
      have hden : 1 - α * β < 0 := by nlinarith
      have hxs : 0 < xStar := div_pos_of_neg_of_neg (by linarith) hden
      have hys : 0 < yStar := div_pos_of_neg_of_neg (by linarith) hden
      have hfx : 1 - xStar - α * yStar = 0 := by dsimp only [xStar, yStar]; field_simp [hden.ne]; ring
      have hfy : 1 - yStar - β * xStar = 0 := by dsimp only [xStar, yStar]; field_simp [show 1 - β * α ≠ 0 by linarith, hden.ne]; ring
      obtain ⟨_, hdeti⟩ := hdet_int xStar yStar hfx hfy
      exact ⟨hxs, hys, by rw [hdeti]; nlinarith [mul_pos (mul_pos hr1 hr2) (mul_pos hxs hys)],
        by rw [htr10]; nlinarith, by rw [hdet10]; nlinarith [mul_pos hr1 hr2],
        by rw [htr01]; nlinarith, by rw [hdet01]; nlinarith [mul_pos hr1 hr2]⟩
    · -- Dominance (`α < 1 ∧ β > 1`)
      intro hα1 hβ1
      refine ⟨by rw [htr10]; nlinarith, by rw [hdet10]; nlinarith [mul_pos hr1 hr2],
        by rw [hdet01]; nlinarith [mul_pos hr1 hr2], ?_⟩
      by_cases hαβ : α * β ≤ 1
      · refine ⟨β * r2 / r1, r2 * (β - 1), div_pos (mul_pos hβ hr2) hr1, mul_pos hr2 (by linarith), ?_⟩
        intro x y t hx hy hdx hdy
        have hderiv : HasDerivAt (fun s => Real.log (y s) - (β * r2 / r1) * Real.log (x s))
            (r2 * (1 - y t - β * x t) - (β * r2 / r1) * (r1 * (1 - x t - α * y t))) t := by
          have hlx := (Real.hasDerivAt_log hx.ne').comp t hdx
          have hly := (Real.hasDerivAt_log hy.ne').comp t hdy
          convert hly.sub (hlx.const_mul (β * r2 / r1)) using 1
          field_simp [hx.ne', hy.ne', hr1.ne']
        refine ⟨hderiv, ?_⟩
        have hval : r2 * (1 - y t - β * x t) - (β * r2 / r1) * (r1 * (1 - x t - α * y t)) =
            -r2 * (β - 1) - r2 * (1 - α * β) * y t := by field_simp [hr1.ne']; ring
        rw [hval]; nlinarith [mul_nonneg (mul_nonneg hr2.le (by linarith : 0 ≤ 1 - α * β)) hy.le]
      · push_neg at hαβ
        refine ⟨r2 / (α * r1), r2 * (1 / α - 1), div_pos hr2 (mul_pos hα hr1),
          mul_pos hr2 (by rw [sub_pos, one_lt_div hα]; exact hα1), ?_⟩
        intro x y t hx hy hdx hdy
        have hderiv : HasDerivAt (fun s => Real.log (y s) - (r2 / (α * r1)) * Real.log (x s))
            (r2 * (1 - y t - β * x t) - (r2 / (α * r1)) * (r1 * (1 - x t - α * y t))) t := by
          have hlx := (Real.hasDerivAt_log hx.ne').comp t hdx
          have hly := (Real.hasDerivAt_log hy.ne').comp t hdy
          convert hly.sub (hlx.const_mul (r2 / (α * r1))) using 1
          field_simp [hx.ne', hy.ne', hr1.ne', hα.ne']
        refine ⟨hderiv, ?_⟩
        have hval : r2 * (1 - y t - β * x t) - (r2 / (α * r1)) * (r1 * (1 - x t - α * y t)) =
            -r2 * (1 / α - 1) - r2 * (α * β - 1) / α * x t := by
          field_simp [hr1.ne', hα.ne']; ring
        rw [hval]
        have : 0 ≤ r2 * (α * β - 1) / α * x t :=
          mul_nonneg (div_nonneg (mul_nonneg hr2.le (by linarith)) hα.le) hx.le
        linarith

/-! ## Section 5: Concrete Quantitative Witnesses -/

/-- Concrete quantitative witnesses verifying all four sections of `D54`. -/
theorem ness_rg_coalescent_bkt_d54_witness :
    -- (1) Sharp TUR witness at `k₊ = 2, k₋ = 1, N = 3`: `3 log 2 > 2`
    (let J := ((2 : ℝ) - 1) / 3
     let D := ((2 : ℝ) + 1) / (2 * 9)
     let σdot := ((2 : ℝ) - 1) * Real.log (2 / 1)
     σdot * (2 * D) / J ^ 2 = 3 * Real.log 2 ∧ 2 < 3 * Real.log 2) ∧
    -- (2) Exact 1D Ising `N = 2, h = 0` partition function `4 cosh(2K)` & KW fixed point
    (∀ K : ℝ, ((isingT K 0) ^ 2).trace = 4 * Real.cosh (2 * K)) ∧
    (kwDual ((1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)) = (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)) ∧
    -- (3) Inspection Paradox (`p = (1/2, 1/2)`, `len = (1, 3)` → `μ = 2, V = 1, 𝔼_bias = 5/2 > 2`)
    (let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let len : Fin 2 → ℝ := ![1, 3]
     ∑ s : Fin 2, p s * len s = 2 ∧
     ∑ s : Fin 2, (p s * len s / 2) * len s = 5 / 2) ∧
    -- (4) Kingman `n = 4` (`T_MRCA = 3/2`, `Var ≤ 4/3`, `L_4 = 11/3`)
    (kingmanTMRCA 4 = 3 / 2 ∧ kingmanVar 4 ≤ 4 / 3 ∧ kingmanTotalBranch 4 = 11 / 3) ∧
    -- (5) Lotka–Volterra coexistence `(1/2, 1/2) → (2/3, 2/3)` vs bistability `(2, 2) → (1/3, 1/3)` saddle
    ((lvCompJac 1 1 (1 / 2) (1 / 2) (2 / 3) (2 / 3)).det = 1 / 3 ∧
     (lvCompJac 1 1 2 2 (1 / 3) (1 / 3)).det = -1 / 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro J D σdot
    have hval : σdot * (2 * D) / J ^ 2 = 3 * Real.log 2 := by
      dsimp only [J, D, σdot]; norm_num; ring
    refine ⟨hval, ?_⟩
    have h := (fluctuation_jarzynski_schnakenberg_and_tur (Ω := Fin 1) (S := Fin 1)).2.2.2
      3 2 1 (by omega) (by norm_num) (by norm_num) (by norm_num)
    have h2 : 2 < (2 - 1) * Real.log (2 / 1) * (2 * ((2 + 1) / (2 * (3 : ℝ) ^ 2))) / (((2 - 1) / (3 : ℝ)) ^ 2) := by
      simpa using h.2
    have hnum : (2 - 1) * Real.log (2 / 1) * (2 * ((2 + 1) / (2 * (3 : ℝ) ^ 2))) / (((2 - 1) / (3 : ℝ)) ^ 2) =
        3 * Real.log 2 := by rw [div_one]; ring
    linarith
  · intro K
    rw [pow_two]
    simp only [isingT, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, sub_zero, Real.cosh_eq]
    have hE2 : Real.exp K * Real.exp K = Real.exp (2 * K) := by rw [← Real.exp_add]; congr 1; ring
    have hEi2 : Real.exp (-K) * Real.exp (-K) = Real.exp (-(2 * K)) := by rw [← Real.exp_add]; congr 1; ring
    rw [hE2, hEi2]; ring
  · exact (ising_rg_kramers_wannier_and_wilson_fisher.2.2.2.2.1 _
      (mul_pos (by norm_num) (Real.log_pos (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])))).2.2.2.mpr rfl
  · intro p len; simp [p, len, Fin.sum_univ_two]; norm_num
  · refine ⟨?_, (fekete_renewal_and_kingman_coalescent (S := Fin 1)).2.2.2.2.2.1 4, ?_⟩
    · rw [(fekete_renewal_and_kingman_coalescent (S := Fin 1)).2.2.2.1 4 (by omega)]; norm_num
    · rw [(fekete_renewal_and_kingman_coalescent (S := Fin 1)).2.2.2.2.2.2 4 (by omega)]; norm_num [Finset.sum_range_succ]
  · constructor <;> (simp [lvCompJac, Matrix.det_fin_two]; norm_num)

end TheoryLab.NNSubRiemannian.D54
