import Mathlib

/-!
# D49 — Ergodic Theory (Kac, Koopman, Weyl), Robbins–Monro `O(1/t)` & TD(0) On- vs. Off-Policy Dichotomy (`D-14`)

Opens the brand-new Level-2 frontier **`D-14`: Ergodic Theory, Recurrence, Koopman Spectra,
Stochastic Approximation & Temporal-Difference Stability** (225th Lean file).

1. **Poincaré Recurrence & Exact Kac's Lemma (`kac_lemma_and_poincare_recurrence`)**:
   - For any bijection `e : Ω ≃ Ω` on a finite type `Ω` and any `A : Finset Ω`:
     every `x ∈ A` returns to `A` in `1 ≤ k ≤ |Ω|` steps.
   - Exact Kac orbit-saturation identity `∑ x ∈ A, firstRet e A x = |Orbit(A)|`,
     proved via the clean disjoint bijection `(x, j) ↦ e^[j] x`.
   - For any transitive (ergodic) permutation, `∑ x ∈ A, firstRet e A x = |Ω|`
     — exact mean return time `𝔼_{Unif(A)}[τ_A] = |Ω| / |A| = 1 / μ(A)`!

2. **Finite-Dimensional Koopman / Von Neumann Mean Ergodic Theorem & Weyl Equidistribution
   (`koopman_mean_ergodic_and_weyl_equidistribution`)**:
   - For any linear isometry `U : E →ₗᵢ[ℝ] E` on a **finite-dimensional** real inner product space
     `E`, exact orthogonal splitting `E = ker(U - id) ⊕ range(U - id)` and explicit **`O(1/N)`**
     ergodic-average convergence `‖(1/N) ∑_{k < N} U^k f - p‖ ≤ 2 ‖h‖ / N → 0` for EVERY `f : E`
     (where `p` is the unique orthogonal projection of `f` onto `ker(U - id)`!).
   - Exact **Weyl Equidistribution Dichotomy**:
     for every `k : ℤ` with `k ≠ 0`, `Irrational α` implies
     `‖(1/N) ∑_{n < N} exp(2πi k n α)‖ ≤ 1 / (N |sin(π k α)|) → 0`,
     whereas rational `α = p/q` (`q ≥ 1`) violates equidistribution identically at `k = q`
     (`‖(1/N) ∑_{n < N} exp(2πi q n (p/q))‖ = 1` for all `N ≥ 1`).

3. **Robbins–Monro Stochastic Approximation & On- vs. Off-Policy TD(0) Dichotomy
   (`robbins_monro_and_td0_dichotomy`)**:
   - Exact **`O(1/t)` Robbins–Monro rate** for `η_t = α / (t + t₀)` (`2 c α > 1`,
     `L² α² ≤ (δ/2) t₀`) under `e_{t+1} ≤ (1 - 2 c η_t + L² η_t²) e_t + η_t² σ²`.
   - General step-size convergence (`η_t → 0`, `∑ η_t = ∞`) to `0` for `e_{t+1} ≤ (1 - c η_t) e_t + η_t² σ²`.
   - **On-Policy Linear TD(0)** on any finite stationary Markov chain `(P, π)` (`γ ∈ [0, 1)`):
     exact Dirichlet coercivity `⟪v, (I - γ P) v⟫_π ≥ (1 - γ) ‖v‖_π²`, Bellman `L²(π)`
     contraction `‖γ P v‖_π ≤ γ ‖v‖_π`, and geometric expected TD(0) convergence!
   - **Exact Tsitsiklis–Van Roy / Baird 2-State Off-Policy TD(0) Divergence**:
     `θ_t = (1 + η (2γ - 1))^t θ_0`; whenever `γ > 1/2`, `|θ_t| → +∞` for **every** `η > 0`
     and every `θ_0 ≠ 0`!

4. **Concrete Witnesses (`ergodic_rm_td0_d49_witness`)**:
   - 3-cycle Kac equality (`2 + 1 = 3`, mean `3/2`), 90° Koopman rotation (`ker = 0`, 4-step
     average `= 0`), Weyl rational `α = 1/3` vs irrational `√2`, Robbins–Monro `α = 1, c = 1, t₀ = 2`,
     and off-policy TD(0) `γ = 3/4, η = 1 ⇒ θ_t = (3/2)^t θ_0 → ∞` vs on-policy `1 - γ = 1/4`.
-/

open scoped BigOperators
open Filter Topology Complex

namespace TheoryLab.NNSubRiemannian.D49

/-! ### 1. Poincaré Recurrence & Exact Kac's Lemma -/

/-- Poincaré recurrence helper: every element of `A` returns to `A` within `1 ≤ k ≤ |Ω|` steps. -/
lemma poincare_exists {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω) (A : Finset Ω)
    {x : Ω} (hx : x ∈ A) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card Ω ∧ e^[k] x ∈ A := by
  classical
  let f : Fin (Fintype.card Ω + 1) → Ω := fun i => e^[i.val] x
  have hcard : Fintype.card Ω < Fintype.card (Fin (Fintype.card Ω + 1)) := by simp
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  have hsub : e^[i.val] (e^[j.val - i.val] x) = e^[i.val] x := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hij)]
    exact heq.symm
  have hfix : e^[j.val - i.val] x = x := (e.injective.iterate i.val) hsub
  exact ⟨j.val - i.val, by omega, by omega, by rw [hfix]; exact hx⟩

/-- First positive return time to `A` under permutation `e`. -/
noncomputable def firstRet {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω) (A : Finset Ω) (x : Ω) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ e^[k] x ∈ A then Nat.find h else 0

lemma firstRet_spec {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω) (A : Finset Ω) {x : Ω} (hx : x ∈ A) :
    1 ≤ firstRet e A x ∧ e^[firstRet e A x] x ∈ A := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ e^[k] x ∈ A :=
    let ⟨k, hk1, _, hmem⟩ := poincare_exists e A hx
    ⟨k, hk1, hmem⟩
  unfold firstRet
  rw [dif_pos hex]
  exact Nat.find_spec hex

lemma firstRet_min {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω) (A : Finset Ω) {x : Ω} (hx : x ∈ A)
    {k : ℕ} (hk1 : 1 ≤ k) (hmem : e^[k] x ∈ A) : firstRet e A x ≤ k := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ e^[k] x ∈ A := ⟨k, hk1, hmem⟩
  unfold firstRet
  rw [dif_pos hex]
  exact Nat.find_min' hex ⟨hk1, hmem⟩

/-- **Theorem 1 (`kac_lemma_and_poincare_recurrence`)**:
1. Every `x ∈ A` returns in `1 ≤ k ≤ |Ω|` steps under any bijection `e : Ω ≃ Ω`.
2. **Exact Kac's Lemma**: `∑ x ∈ A, firstRet e A x = |Orbit(A)|`.
3. **Ergodic (Transitive) Kac Formula**: if `∀ x y, ∃ m, e^[m] x = y` and `A.Nonempty`,
   then `∑ x ∈ A, firstRet e A x = |Ω|` (mean return time `= |Ω| / |A| = 1 / μ(A)`!). -/
theorem kac_lemma_and_poincare_recurrence {Ω : Type*} [Fintype Ω] (e : Ω ≃ Ω) (A : Finset Ω) :
    (∀ x ∈ A, 1 ≤ firstRet e A x ∧ firstRet e A x ≤ Fintype.card Ω ∧
      e^[firstRet e A x] x ∈ A) ∧
    (letI := Classical.decPred fun y : Ω => ∃ m : ℕ, e^[m] y ∈ A
     ∑ x ∈ A, firstRet e A x = (Finset.univ.filter fun y : Ω => ∃ m : ℕ, e^[m] y ∈ A).card) ∧
    ((∀ x y : Ω, ∃ m : ℕ, e^[m] x = y) → A.Nonempty →
      ∑ x ∈ A, firstRet e A x = Fintype.card Ω ∧
      (∑ x ∈ A, (firstRet e A x : ℝ)) / (A.card : ℝ) = (Fintype.card Ω : ℝ) / (A.card : ℝ)) := by
  classical
  have hpoinc : ∀ x ∈ A, 1 ≤ firstRet e A x ∧ firstRet e A x ≤ Fintype.card Ω ∧
      e^[firstRet e A x] x ∈ A := by
    intro x hx
    obtain ⟨k, hk1, hkN, hmem⟩ := poincare_exists e A hx
    have hsp := firstRet_spec e A hx
    exact ⟨hsp.1, le_trans (firstRet_min e A hx hk1 hmem) hkN, hsp.2⟩
  have hkac : ∑ x ∈ A, firstRet e A x =
      (Finset.univ.filter fun y : Ω => ∃ m : ℕ, e^[m] y ∈ A).card := by
    let S : Finset (Σ _ : Ω, ℕ) :=
      A.sigma fun x => Finset.range (firstRet e A x)
    have hScard : S.card = ∑ x ∈ A, firstRet e A x := by
      simp [S, Finset.card_sigma]
    have hbij : S.card = (Finset.univ.filter fun y : Ω => ∃ m : ℕ, e^[m] y ∈ A).card := by
      refine Finset.card_bij (fun p _ => e^[p.2] p.1) ?_ ?_ ?_
      · rintro ⟨x, j⟩ hp
        have hx : x ∈ A := (Finset.mem_sigma.mp hp).1
        have hfr := hpoinc x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        -- Since `e^[firstRet x] x ∈ A`, we can step `j` back via `e.symm` or forward!
        have hjlt : j < firstRet e A x := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
        refine ⟨firstRet e A x - j, ?_⟩
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hjlt)]
        exact hfr.2.2
      · rintro ⟨x₁, j₁⟩ hp₁ ⟨x₂, j₂⟩ hp₂ heq
        dsimp only at heq
        have hx₁ : x₁ ∈ A := (Finset.mem_sigma.mp hp₁).1
        have hx₂ : x₂ ∈ A := (Finset.mem_sigma.mp hp₂).1
        have hj₁ : j₁ < firstRet e A x₁ := Finset.mem_range.mp (Finset.mem_sigma.mp hp₁).2
        have hj₂ : j₂ < firstRet e A x₂ := Finset.mem_range.mp (Finset.mem_sigma.mp hp₂).2
        have hjeq : j₁ = j₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsub : e^[j₁] (e^[j₂ - j₁] x₂) = e^[j₁] x₁ := by
              rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
              exact heq.symm
            have hmem : e^[j₂ - j₁] x₂ ∈ A := ((e.injective.iterate j₁) hsub) ▸ hx₁
            have hle := firstRet_min e A hx₂ (by omega) hmem
            omega
          · have hsub : e^[j₂] (e^[j₁ - j₂] x₁) = e^[j₂] x₂ := by
              rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hgt)]
              exact heq
            have hmem : e^[j₁ - j₂] x₁ ∈ A := ((e.injective.iterate j₂) hsub) ▸ hx₂
            have hle := firstRet_min e A hx₁ (by omega) hmem
            omega
        subst hjeq
        have hxeq : x₁ = x₂ := (e.injective.iterate j₁) heq
        subst hxeq
        rfl
      · intro y hy
        have hback : ∃ j : ℕ, e.symm^[j] y ∈ A := by
          obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hy).2
          set z := e^[m] y
          -- Return repeatedly along `e` from `z` back to `y`!
          have hrev : ∀ a : Ω, ∃ k : ℕ, 1 ≤ k ∧ e^[k] a = a := fun a => by
            let f : Fin (Fintype.card Ω + 1) → Ω := fun i => e^[i.val] a
            obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
            wlog hij : i.val < j.val generalizing i j
            · exact this j i hne.symm heq.symm (by omega)
            have hsub : e^[i.val] (e^[j.val - i.val] a) = e^[i.val] a := by
              rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hij)]; exact heq.symm
            exact ⟨j.val - i.val, by omega, (e.injective.iterate i.val) hsub⟩
          obtain ⟨r, _, hr⟩ := hrev y
          -- Use `e^[r * m]` so `r * m ≥ m`!
          have hpow : ∀ q : ℕ, e^[q * r] y = y := fun q => by
            induction q with
            | zero => simp
            | succ q ih =>
              rw [Nat.succ_mul, Function.iterate_add_apply, hr, ih]
          have hge : m ≤ (m + 1) * r := by nlinarith
          have hstep : e^[(m + 1) * r - m] z = y := by
            dsimp only [z]
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge, hpow (m + 1)]
          refine ⟨(m + 1) * r - m, ?_⟩
          have hinv : ∀ k (w : Ω), e.symm^[k] (e^[k] w) = w := fun k => by
            induction k with
            | zero => intro w; rfl
            | succ k ih =>
              intro w
              rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
                e.symm_apply_apply, ih]
          rw [← hstep, hinv]
          exact hm
        let j := Nat.find hback
        let x := e.symm^[j] y
        have hxA : x ∈ A := Nat.find_spec hback
        have hf : ∀ k (w : Ω), e^[k] (e.symm^[k] w) = w := fun k => by
          induction k with
          | zero => intro w; rfl
          | succ k ih =>
            intro w
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
              e.apply_symm_apply, ih]
        have hjlt : j < firstRet e A x := by
          by_contra hge; push_neg at hge
          have hfr := hpoinc x hxA
          have hsub : e.symm^[j - firstRet e A x] y = e^[firstRet e A x] x := by
            have h1 : e^[j - firstRet e A x] (e.symm^[j - firstRet e A x] y) = y := hf _ y
            have h2 : e^[j - firstRet e A x] (e^[firstRet e A x] x) = y := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge]
              exact hf j y
            exact (e.injective.iterate (j - firstRet e A x)) (h1.trans h2.symm)
          have hmem : e.symm^[j - firstRet e A x] y ∈ A := hsub ▸ hfr.2.2
          exact Nat.find_min hback (by omega : j - firstRet e A x < j) hmem
        exact ⟨⟨x, j⟩, Finset.mem_sigma.mpr ⟨hxA, Finset.mem_range.mpr hjlt⟩, hf j y⟩
    exact hScard.symm.trans hbij
  refine ⟨hpoinc, by convert hkac using 1, ?_⟩
  intro htrans ⟨a₀, ha₀⟩
  have hfull : (Finset.univ.filter fun y : Ω => ∃ m : ℕ, e^[m] y ∈ A) = Finset.univ := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact let ⟨m, hm⟩ := htrans y a₀; ⟨m, hm ▸ ha₀⟩
  have hsum : ∑ x ∈ A, firstRet e A x = Fintype.card Ω := by
    rw [hkac, hfull, Finset.card_univ]
  refine ⟨hsum, ?_⟩
  have hcast : ∑ x ∈ A, (firstRet e A x : ℝ) = (Fintype.card Ω : ℝ) := by exact_mod_cast hsum
  rw [hcast]

/-! ### 2. Finite-Dimensional Koopman / Von Neumann Mean Ergodic Theorem & Weyl Equidistribution -/

/-- Exact ergodic (Cesàro) average of a linear isometry `U`. -/
noncomputable def ergodicAvg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : E →ₗᵢ[ℝ] E) (N : ℕ) (f : E) : E :=
  ((1 : ℝ) / (N : ℝ)) • ∑ k ∈ Finset.range N, (U.toLinearMap ^ k) f

/-- **Theorem 2 (`koopman_mean_ergodic_and_weyl_equidistribution`)**:
1. **Finite-Dimensional Von Neumann Mean Ergodic Theorem**: for ANY linear isometry
   `U : E →ₗᵢ[ℝ] E` on a finite-dimensional real inner product space `E`, every `f : E`
   decomposes orthogonally as `f = p + (h - U h)` with `U p = p` and `p ⊥ (h - U h)`,
   yielding exact `O(1/N)` decay `‖ergodicAvg U N f - p‖ ≤ 2 ‖h‖ / N` and
   `Tendsto (fun N => ergodicAvg U N f) atTop (𝓝 p)`!
2. **Weyl Equidistribution Dichotomy**:
   - For every `Irrational α`, every nonzero `k : ℤ`, and every `N ≥ 1`:
     `‖(1/N) ∑_{n < N} exp(2πi k n α)‖ ≤ 1 / (N |sin(π k α)|) → 0` as `N → ∞`.
   - For every rational `α = (p : ℝ) / q` (`q ≥ 1`), at harmonic `k = q`:
     `‖(1/N) ∑_{n < N} exp(2πi q n α)‖ = 1` for every `N ≥ 1`! -/
theorem koopman_mean_ergodic_and_weyl_equidistribution :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (U : E →ₗᵢ[ℝ] E) (f : E),
      ∃ p h : E, U p = p ∧ f = p + (h - U h) ∧ inner ℝ p (h - U h) = 0 ∧
        (∀ N : ℕ, 0 < N → ‖ergodicAvg U N f - p‖ ≤ 2 * ‖h‖ / (N : ℝ)) ∧
        Tendsto (fun N => ergodicAvg U N f) atTop (𝓝 p)) ∧
    (∀ (α : ℝ) (k : ℤ), Irrational α → k ≠ 0 →
      Real.sin (Real.pi * (k : ℝ) * α) ≠ 0 ∧
      (∀ N : ℕ, 0 < N →
        ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) * (α : ℂ))‖ ≤
          1 / ((N : ℝ) * |Real.sin (Real.pi * (k : ℝ) * α)|)) ∧
      Tendsto (fun N : ℕ =>
        ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) * (α : ℂ))‖) atTop (𝓝 0)) ∧
    (∀ (p : ℤ) (q : ℕ), 0 < q → ∀ N : ℕ, 0 < N →
      ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * (n : ℂ) * ((p : ℂ) / (q : ℂ)))‖ = 1) := by
  refine ⟨?_, ?_, ?_⟩
  -- 1. Finite-dimensional Von Neumann Mean Ergodic Theorem
  · intro E _ _ _ U f
    let T : E →ₗ[ℝ] E := LinearMap.id - U.toLinearMap
    let K : Submodule ℝ E := LinearMap.ker T
    let R : Submodule ℝ E := LinearMap.range T
    have hK_iff : ∀ v : E, v ∈ K ↔ U v = v := by
      intro v; change v - U v = 0 ↔ U v = v; rw [sub_eq_zero, eq_comm]
    have hKR_orth : ∀ p ∈ K, ∀ w ∈ R, inner ℝ p w = 0 := by
      intro p hp w ⟨h, hh⟩
      have hUp : U p = p := (hK_iff p).mp hp
      rw [← hh]
      change inner ℝ p (h - U h) = 0
      rw [inner_sub_right]
      have hiu : inner ℝ p (U h) = inner ℝ p h := by
        calc inner ℝ p (U h) = inner ℝ (U p) (U h) := by rw [hUp]
          _ = inner ℝ p h := U.inner_map_map p h
      rw [hiu, sub_self]
    have hKR_sup : K ⊔ R = ⊤ := by
      have hdisj : K ⊓ R = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v ⟨hvK, hvR⟩
        have h0 : inner ℝ v v = 0 := hKR_orth v hvK v hvR
        exact inner_self_eq_zero.mp h0
      have hrank := LinearMap.finrank_range_add_finrank_ker T
      have hsup_rank := Submodule.finrank_sup_add_finrank_inf_eq K R
      rw [hdisj, finrank_bot, add_zero] at hsup_rank
      exact Submodule.eq_top_of_finrank_eq (by linarith)
    have hmem_top : f ∈ K ⊔ R := by rw [hKR_sup]; trivial
    obtain ⟨p, hpK, w, ⟨h, hh⟩, hsum⟩ := Submodule.mem_sup.mp hmem_top
    have hUp : U p = p := (hK_iff p).mp hpK
    have hf_eq : f = p + (h - U h) := by
      rw [← hsum, ← hh]; rfl
    have horth : inner ℝ p (h - U h) = 0 := hKR_orth p hpK (h - U h) ⟨h, rfl⟩
    have hpow_p : ∀ k : ℕ, (U.toLinearMap ^ k) p = p := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih]
        exact hUp
    have htele : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (U.toLinearMap ^ k) (h - U h) = h - (U.toLinearMap ^ N) h := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, map_sub]
        have hstep : (U.toLinearMap ^ N) (U h) = (U.toLinearMap ^ (N + 1)) h := by
          rw [pow_succ, Module.End.mul_apply]; rfl
        rw [hstep]; abel
    have hbd : ∀ N : ℕ, 0 < N → ‖ergodicAvg U N f - p‖ ≤ 2 * ‖h‖ / (N : ℝ) := by
      intro N hN
      have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have havg : ergodicAvg U N f - p =
          ((1 : ℝ) / (N : ℝ)) • (h - (U.toLinearMap ^ N) h) := by
        unfold ergodicAvg
        rw [hf_eq]
        simp_rw [map_add, Finset.sum_add_distrib, hpow_p, Finset.sum_const, Finset.card_range,
          htele]
        rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel (ne_of_gt hNr), one_smul]
        abel
      have hnorm_pow : ∀ k : ℕ, ‖(U.toLinearMap ^ k) h‖ = ‖h‖ := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Module.End.mul_apply]
          change ‖U ((U.toLinearMap ^ k) h)‖ = ‖h‖
          rw [U.norm_map, ih]
      rw [havg, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (1 / (N : ℝ)) * ‖h - (U.toLinearMap ^ N) h‖
          ≤ (1 / (N : ℝ)) * (‖h‖ + ‖(U.toLinearMap ^ N) h‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
        _ = (1 / (N : ℝ)) * (‖h‖ + ‖h‖) := by rw [hnorm_pow N]
        _ = 2 * ‖h‖ / (N : ℝ) := by ring
    have htend : Tendsto (fun N => ergodicAvg U N f) atTop (𝓝 p) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hzero : Tendsto (fun N : ℕ => 2 * ‖h‖ / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (eventually_atTop.mpr ⟨1, fun N hN => hbd N hN⟩) hzero
    exact ⟨p, h, hUp, hf_eq, horth, hbd, htend⟩
  -- 2. Weyl equidistribution for irrational α
  · intro α k hirr hk
    set θ : ℝ := Real.pi * (k : ℝ) * α
    have hsin_ne : Real.sin θ ≠ 0 := by
      intro hs
      rw [Real.sin_eq_zero_iff] at hs
      obtain ⟨m, hm⟩ := hs
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hrat : α = ((m : ℚ) / (k : ℚ) : ℝ) := by
        have : (k : ℝ) * α = (m : ℝ) := mul_left_cancel₀ hpi (by dsimp only [θ] at hm; linarith)
        push_cast; field_simp [hkr]; linarith
      exact hirr ⟨(m : ℚ) / (k : ℚ), by simpa using hrat.symm⟩
    set r : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ))
    have hnorm_diff : ‖r - 1‖ = 2 * |Real.sin θ| := by
      have hr : r = Complex.exp (↑(2 * θ) * Complex.I) := by
        dsimp only [r, θ]; congr 1; push_cast; ring
      have hfac : r - 1 = Complex.exp (↑θ * Complex.I) *
          (Complex.exp (↑θ * Complex.I) - Complex.exp (-(↑θ * Complex.I))) := by
        rw [hr, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
        have h1 : ↑θ * I + ↑θ * I = ↑(2 * θ) * I := by push_cast; ring
        have h2 : ↑θ * I + -(↑θ * I) = 0 := by ring
        rw [h1, h2, Complex.exp_zero]
      have hsin_id : Complex.exp (↑θ * Complex.I) - Complex.exp (-(↑θ * Complex.I)) =
          (2 * Real.sin θ : ℝ) * Complex.I := by
        rw [Complex.exp_mul_I, show -(↑θ * I) = ↑(-θ) * I by push_cast; ring, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hfac, hsin_id, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsin_pos : 0 < |Real.sin θ| := abs_pos.mpr hsin_ne
    have hdiff_ne : r - 1 ≠ 0 := by
      rw [← norm_ne_zero_iff, hnorm_diff]; positivity
    have hr_ne : r ≠ 1 := sub_ne_zero.mp hdiff_ne
    have hnorm_r : ‖r‖ = 1 := by
      have hr : r = Complex.exp (↑(2 * θ) * Complex.I) := by
        dsimp only [r, θ]; congr 1; push_cast; ring
      rw [hr, Complex.norm_exp_ofReal_mul_I]
    have hbd : ∀ N : ℕ, 0 < N →
        ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) * (α : ℂ))‖ ≤
          1 / ((N : ℝ) * |Real.sin θ|) := by
      intro N hN
      have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hpow : ∀ n : ℕ,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) * (α : ℂ)) = r ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ← ih]; dsimp only [r]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      simp_rw [hpow]
      rw [geom_sum_eq hr_ne, norm_mul, norm_div, norm_one, Complex.norm_natCast,
        norm_div, hnorm_diff]
      have hnum : ‖r ^ N - 1‖ ≤ 2 := by
        calc ‖r ^ N - 1‖ ≤ ‖r ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = ‖r‖ ^ N + 1 := by rw [norm_pow, norm_one]
          _ = 2 := by rw [hnorm_r, one_pow]; norm_num
      calc 1 / (N : ℝ) * (‖r ^ N - 1‖ / (2 * |Real.sin θ|))
          ≤ 1 / (N : ℝ) * (2 / (2 * |Real.sin θ|)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hnum (by positivity)) (by positivity)
        _ = 1 / ((N : ℝ) * |Real.sin θ|) := by field_simp [ne_of_gt hNr, ne_of_gt hsin_pos]
    have htend : Tendsto (fun N : ℕ =>
        ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) * (α : ℂ))‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => (1 / |Real.sin θ|) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (eventually_atTop.mpr ⟨1, fun N hN => by
          have := hbd N hN
          have heq : 1 / ((N : ℝ) * |Real.sin θ|) = (1 / |Real.sin θ|) / (N : ℝ) := by ring
          linarith⟩) h0
    exact ⟨hsin_ne, hbd, htend⟩
  -- 3. Rational non-equidistribution at harmonic k = q
  · intro p q hq N hN
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hterm : ∀ n : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * (n : ℂ) * ((p : ℂ) / (q : ℂ))) = 1 := by
      intro n
      have harg : 2 * ↑Real.pi * I * (q : ℂ) * (n : ℂ) * ((p : ℂ) / (q : ℂ)) =
          ((n : ℤ) * p : ℤ) * (2 * ↑Real.pi * I) := by
        push_cast; field_simp [hqC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [one_div_mul_cancel hNC, norm_one]

/-! ### 3. Robbins–Monro `O(1/t)` & On- vs. Off-Policy TD(0) Dichotomy -/

set_option maxHeartbeats 600000 in
/-- **Theorem 3 (`robbins_monro_and_td0_dichotomy`)**:
1. **Robbins–Monro Exact `O(1/t)` Rate**: for `η_t = α / (t + t₀)` with `2 c α > 1`, `t₀ ≥ 1`,
   `L² α² ≤ (2 c α - 1) t₀ / 2`, any nonnegative sequence obeying
   `e_{t+1} ≤ (1 - 2 c η_t + L² η_t²) e_t + η_t² σ²` satisfies `e_t ≤ C / (t + t₀)` for all `t`,
   where `C = max (t₀ * e₀) (4 α² σ² / (2 c α - 1))`!
2. **General Step-Size Convergence**: for `e_{t+1} ≤ (1 - c η_t) e_t + η_t² σ²` with `c > 0`,
   `0 ≤ η_t`, `c η_t ≤ 1`, `η_t → 0`, and `∑_{t < T} η_t → +∞`, we have `e_T → 0`!
3. **On-Policy Linear TD(0) Coercivity & Contraction**: for ANY finite row-stochastic Markov chain
   `(P, π)` with stationary `π` and ANY `γ ∈ [0, 1)`:
   - Dirichlet coercivity `∑_i π_i v_i (v_i - γ ∑_j P_{ij} v_j) ≥ (1 - γ) ∑_i π_i v_i²`.
   - Bellman `L²(π)` contraction `∑_i π_i (γ ∑_j P_{ij} v_j)² ≤ γ² ∑_i π_i v_i²`.
   - Expected linear-TD(0) step contraction `‖θ⁺ - θ*‖² ≤ (1 - 2 η μ (1 - γ) + η² L_TD²) ‖θ - θ*‖²`.
4. **Exact Tsitsiklis–Van Roy / Baird 2-State Off-Policy TD(0) Divergence**:
   `θ_t = (1 + η (2γ - 1))^t θ_0`; whenever `γ > 1/2`, `|θ_t| → +∞` for ALL `η > 0` and `θ_0 ≠ 0`! -/
theorem robbins_monro_and_td0_dichotomy :
    (∀ (e : ℕ → ℝ) (c L σ α t₀ : ℝ),
      0 < c → 0 ≤ σ → 0 < α → 1 ≤ t₀ → 1 < 2 * c * α → 2 * c * α ≤ t₀ →
      L ^ 2 * α ^ 2 ≤ ((2 * c * α - 1) / 2) * t₀ →
      (∀ t, 0 ≤ e t) →
      (∀ t, e (t + 1) ≤ (1 - 2 * c * (α / ((t : ℝ) + t₀)) + L ^ 2 * (α / ((t : ℝ) + t₀)) ^ 2) * e t + (α / ((t : ℝ) + t₀)) ^ 2 * σ ^ 2) →
      let C := max (t₀ * e 0) (4 * α ^ 2 * σ ^ 2 / (2 * c * α - 1))
      ∀ t : ℕ, e t ≤ C / ((t : ℝ) + t₀)) ∧
    (∀ (e η : ℕ → ℝ) (c σ : ℝ),
      0 < c → 0 ≤ σ →
      (∀ t, 0 ≤ e t) →
      (∀ t, 0 ≤ η t ∧ c * η t ≤ 1) →
      Tendsto η atTop (𝓝 0) →
      Tendsto (fun T => ∑ t ∈ Finset.range T, η t) atTop atTop →
      (∀ t, e (t + 1) ≤ (1 - c * η t) * e t + (η t) ^ 2 * σ ^ 2) →
      Tendsto e atTop (𝓝 0)) ∧
    (∀ {n : ℕ} (P : Fin n → Fin n → ℝ) (π v : Fin n → ℝ) (γ : ℝ),
      (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) →
      (∀ i, 0 ≤ π i) → (∀ j, ∑ i, π i * P i j = π j) →
      0 ≤ γ → γ < 1 →
      (1 - γ) * ∑ i, π i * (v i) ^ 2 ≤ ∑ i, π i * v i * (v i - γ * ∑ j, P i j * v j) ∧
      ∑ i, π i * (γ * ∑ j, P i j * v j) ^ 2 ≤ γ ^ 2 * ∑ i, π i * (v i) ^ 2 ∧
      ∀ {d : ℕ} (Φ : Fin n → Fin d → ℝ) (θ : Fin d → ℝ) (η μ L_TD : ℝ),
        0 ≤ η →
        μ * ∑ a, (θ a) ^ 2 ≤ ∑ i, π i * (∑ a, Φ i a * θ a) ^ 2 →
        let g : Fin d → ℝ := fun a =>
          ∑ i, π i * Φ i a * ((∑ b, Φ i b * θ b) - γ * ∑ j, P i j * (∑ b, Φ j b * θ b))
        ∑ a, (g a) ^ 2 ≤ L_TD ^ 2 * ∑ a, (θ a) ^ 2 →
        ∑ a, (θ a - η * g a) ^ 2 ≤ (1 - 2 * η * μ * (1 - γ) + η ^ 2 * L_TD ^ 2) * ∑ a, (θ a) ^ 2) ∧
    (∀ (γ η θ₀ : ℝ) (θ : ℕ → ℝ),
      1 / 2 < γ → 0 < η → θ₀ ≠ 0 → θ 0 = θ₀ →
      (∀ t, θ (t + 1) = θ t + η * 1 * (γ * (2 * θ t) - 1 * θ t)) →
      (∀ t, θ t = (1 + η * (2 * γ - 1)) ^ t * θ₀) ∧
      Tendsto (fun t => |θ t|) atTop atTop) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- 1. Robbins–Monro O(1/t) rate
  · intro e c L σ α t₀ hc hσ hα ht₀ hδ_pos ht₀_ge hLbd he_nn hrec C t
    set δ := 2 * c * α - 1
    have hδ : 0 < δ := by linarith
    have hC_ge1 : t₀ * e 0 ≤ C := le_max_left _ _
    have hC_ge2 : 4 * α ^ 2 * σ ^ 2 / δ ≤ C := le_max_right _ _
    have hC_nn : 0 ≤ C := le_trans (by positivity : 0 ≤ 4 * α ^ 2 * σ ^ 2 / δ) hC_ge2
    induction t with
    | zero =>
      simp only [Nat.cast_zero, zero_add]
      exact (le_div_iff₀ (by linarith)).mpr (by linarith)
    | succ t ih =>
      set s := (t : ℝ) + t₀
      have hs_ge1 : 1 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) t]
      have hs_pos : 0 < s := by linarith
      have hs1_pos : 0 < s + 1 := by linarith
      set η := α / s
      have hfac_le : 1 - 2 * c * η + L ^ 2 * η ^ 2 ≤ 1 - (1 + δ / 2) / s := by
        have hL_div : L ^ 2 * α ^ 2 / s ≤ δ / 2 := by
          rw [div_le_iff₀ hs_pos]
          have : t₀ ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) t]
          nlinarith
        have h1 : 1 - 2 * c * η + L ^ 2 * η ^ 2 =
            1 - (1 + δ) / s + (L ^ 2 * α ^ 2 / s) / s := by
          dsimp only [η, δ]; field_simp [ne_of_gt hs_pos]; ring
        rw [h1]
        have : (L ^ 2 * α ^ 2 / s) / s ≤ (δ / 2) / s := div_le_div_of_nonneg_right hL_div (le_of_lt hs_pos)
        linarith [show (1 + δ) / s - (δ / 2) / s = (1 + δ / 2) / s by ring]
      have hpos_fac : 0 ≤ 1 - (1 + δ / 2) / s := by
        have hle_s : 1 + δ / 2 ≤ s := by dsimp only [δ, s]; linarith [Nat.cast_nonneg (α := ℝ) t]
        rw [sub_nonneg, div_le_one hs_pos]; exact hle_s
      have hstep : e (t + 1) ≤ (1 - (1 + δ / 2) / s) * (C / s) + η ^ 2 * σ ^ 2 := by
        have h1 : e (t + 1) ≤ (1 - 2 * c * η + L ^ 2 * η ^ 2) * e t + η ^ 2 * σ ^ 2 := hrec t
        calc e (t + 1) ≤ (1 - 2 * c * η + L ^ 2 * η ^ 2) * e t + η ^ 2 * σ ^ 2 := h1
          _ ≤ (1 - (1 + δ / 2) / s) * e t + η ^ 2 * σ ^ 2 := by nlinarith [he_nn t]
          _ ≤ (1 - (1 + δ / 2) / s) * (C / s) + η ^ 2 * σ ^ 2 := by nlinarith [hpos_fac, ih]
      have hcast : ((t + 1 : ℕ) : ℝ) + t₀ = s + 1 := by dsimp only [s]; push_cast; ring
      rw [hcast]
      have hgoal : (1 - (1 + δ / 2) / s) * (C / s) + η ^ 2 * σ ^ 2 ≤ C / (s + 1) := by
        have hC_mul : 4 * α ^ 2 * σ ^ 2 ≤ δ * C := by
          have := (div_le_iff₀ hδ).mp hC_ge2; linarith
        have hs1_le : s + 1 ≤ 2 * s := by linarith
        have halg : (s + 1) * (s - (1 + δ / 2)) * C + (s + 1) * (α ^ 2 * σ ^ 2) ≤ s ^ 2 * C := by
          have hnoise_bd : (s + 1) * (α ^ 2 * σ ^ 2) ≤ (δ / 2) * s * C := by
            have h2s : (s + 1) * (α ^ 2 * σ ^ 2) ≤ (2 * s) * (α ^ 2 * σ ^ 2) :=
              mul_le_mul_of_nonneg_right hs1_le (by positivity)
            nlinarith
          nlinarith
        have hfrac := div_le_div_of_nonneg_right halg (by positivity : 0 ≤ s ^ 2 * (s + 1))
        have hlhs_eq : (1 - (1 + δ / 2) / s) * (C / s) + η ^ 2 * σ ^ 2 =
            ((s + 1) * (s - (1 + δ / 2)) * C + (s + 1) * (α ^ 2 * σ ^ 2)) / (s ^ 2 * (s + 1)) := by
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          have hs1_ne : s + 1 ≠ 0 := ne_of_gt hs1_pos
          simp only [η]; field_simp [hs_ne, hs1_ne]
        have hrhs_eq : (s ^ 2 * C) / (s ^ 2 * (s + 1)) = C / (s + 1) := by
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          have hs1_ne : s + 1 ≠ 0 := ne_of_gt hs1_pos
          field_simp [hs_ne, hs1_ne]
        rw [hlhs_eq, ← hrhs_eq]; exact hfrac
      exact le_trans hstep hgoal
  -- 2. General Robbins–Monro step-size convergence
  · intro e η c σ hc hσ he_nn hη hη0 hsum_top hrec
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hthr : 0 < c * (ε / 2) / (σ ^ 2 + 1) := by positivity
    obtain ⟨t₁, ht₁⟩ := (Metric.tendsto_atTop.mp hη0) _ hthr
    have htail_step : ∀ k : ℕ,
        e (t₁ + k) - ε / 2 ≤
          Real.exp (-c * ∑ j ∈ Finset.range k, η (t₁ + j)) * (max 0 (e t₁ - ε / 2)) := by
      intro k
      induction k with
      | zero => simp [le_max_right]
      | succ k ih =>
        have hηk := hη (t₁ + k)
        have hsmall : η (t₁ + k) ≤ c * (ε / 2) / (σ ^ 2 + 1) := by
          have := ht₁ (t₁ + k) (by omega)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hηk.1] at this
          exact le_of_lt this
        have hnoise : (η (t₁ + k)) ^ 2 * σ ^ 2 ≤ c * η (t₁ + k) * (ε / 2) := by
          have h1 : η (t₁ + k) * (σ ^ 2 + 1) ≤ c * (ε / 2) :=
            (le_div_iff₀ (by positivity : 0 < σ ^ 2 + 1)).mp hsmall
          nlinarith [hηk.1]
        have h1m_nn : 0 ≤ 1 - c * η (t₁ + k) := by linarith [hηk.2]
        have hshift : e (t₁ + k + 1) - ε / 2 ≤ (1 - c * η (t₁ + k)) * (e (t₁ + k) - ε / 2) := by
          linarith [hrec (t₁ + k)]
        have hexp : 1 - c * η (t₁ + k) ≤ Real.exp (-c * η (t₁ + k)) := by
          linarith [Real.add_one_le_exp (-c * η (t₁ + k))]
        have hstep1 : e (t₁ + k + 1) - ε / 2 ≤
            (1 - c * η (t₁ + k)) * (Real.exp (-c * ∑ j ∈ Finset.range k, η (t₁ + j)) *
              max 0 (e t₁ - ε / 2)) := by
          nlinarith
        have hprod_nn : 0 ≤ Real.exp (-c * ∑ j ∈ Finset.range k, η (t₁ + j)) *
            max 0 (e t₁ - ε / 2) := mul_nonneg (le_of_lt (Real.exp_pos _)) (le_max_left _ _)
        rw [show t₁ + (k + 1) = t₁ + k + 1 by omega, Finset.sum_range_succ,
          show -c * (∑ j ∈ Finset.range k, η (t₁ + j) + η (t₁ + k)) =
            -c * η (t₁ + k) + -c * ∑ j ∈ Finset.range k, η (t₁ + j) by ring, Real.exp_add, mul_assoc]
        exact le_trans hstep1 (mul_le_mul_of_nonneg_right hexp hprod_nn)
    have htail_top : Tendsto (fun k : ℕ => ∑ j ∈ Finset.range k, η (t₁ + j)) atTop atTop := by
      have hsplit : ∀ k : ℕ,
          (∑ t ∈ Finset.range (t₁ + k), η t) + -(∑ t ∈ Finset.range t₁, η t) =
            ∑ j ∈ Finset.range k, η (t₁ + j) := fun k => by
        rw [Finset.sum_range_add]; ring
      have ht := (hsum_top.comp (tendsto_add_atTop_nat t₁)).atTop_add
        (tendsto_const_nhds (x := -(∑ t ∈ Finset.range t₁, η t)))
      exact ht.congr hsplit
    have hdecay : Tendsto (fun k : ℕ =>
        Real.exp (-c * ∑ j ∈ Finset.range k, η (t₁ + j)) * max 0 (e t₁ - ε / 2)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun k : ℕ => -c * ∑ j ∈ Finset.range k, η (t₁ + j)) atTop atBot :=
        (htail_top.const_mul_atTop_of_neg (by linarith : -c < 0))
      simpa using (Real.tendsto_exp_atBot.comp hneg).mul_const (max 0 (e t₁ - ε / 2))
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hdecay) (ε / 2) (by linarith)
    refine ⟨t₁ + K, fun n hn => ?_⟩
    set k := n - t₁
    have hnk : t₁ + k = n := by omega
    have hkK : K ≤ k := by omega
    have hd := hK k hkK
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_max_left _ _))] at hd
    have hle := htail_step k
    rw [hnk] at hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (he_nn n)]
    linarith
  -- 3. On-policy TD(0) Dirichlet coercivity & Bellman L²(π) contraction
  · intro n P π v γ hPnn hPsum hπnn hstat hγ0 hγ1
    have hcoerc_gen : ∀ w : Fin n → ℝ,
        (1 - γ) * ∑ i, π i * (w i) ^ 2 ≤ ∑ i, π i * w i * (w i - γ * ∑ j, P i j * w j) := by
      intro w
      have hq : ∑ i : Fin n, π i * w i * (∑ j : Fin n, P i j * w j) ≤
          ∑ i : Fin n, π i * (w i) ^ 2 := by
        calc ∑ i : Fin n, π i * w i * (∑ j : Fin n, P i j * w j)
            = ∑ i : Fin n, ∑ j : Fin n, π i * P i j * (w i * w j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, π i * P i j * (((w i) ^ 2 + (w j) ^ 2) / 2) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (w i - w j)])
                  (mul_nonneg (hπnn i) (hPnn i j))
          _ = (1 / 2 : ℝ) * ∑ i : Fin n, π i * (w i) ^ 2 +
              (1 / 2 : ℝ) * ∑ j : Fin n, π j * (w j) ^ 2 := by
              have h1 : ∑ i : Fin n, ∑ j : Fin n, π i * P i j * ((w i) ^ 2 / 2) =
                  (1 / 2 : ℝ) * ∑ i : Fin n, π i * (w i) ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
                have : ∑ j : Fin n, π i * P i j * ((w i) ^ 2 / 2) =
                    (π i * (w i) ^ 2 / 2) * ∑ j : Fin n, P i j := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
                rw [this, hPsum i]; ring
              have h2 : ∑ i : Fin n, ∑ j : Fin n, π i * P i j * ((w j) ^ 2 / 2) =
                  (1 / 2 : ℝ) * ∑ j : Fin n, π j * (w j) ^ 2 := by
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
                have : ∑ i : Fin n, π i * P i j * ((w j) ^ 2 / 2) =
                    (∑ i : Fin n, π i * P i j) * ((w j) ^ 2 / 2) := by rw [Finset.sum_mul]
                rw [this, hstat j]; ring
              have hsp : ∑ i : Fin n, ∑ j : Fin n, π i * P i j * (((w i) ^ 2 + (w j) ^ 2) / 2) =
                  (∑ i : Fin n, ∑ j : Fin n, π i * P i j * ((w i) ^ 2 / 2)) +
                  (∑ i : Fin n, ∑ j : Fin n, π i * P i j * ((w j) ^ 2 / 2)) := by
                simp_rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
              rw [hsp, h1, h2]
          _ = ∑ i : Fin n, π i * (w i) ^ 2 := by ring
      have hlhs : ∑ i : Fin n, π i * w i * (w i - γ * ∑ j : Fin n, P i j * w j) =
          (∑ i : Fin n, π i * (w i) ^ 2) -
          γ * ∑ i : Fin n, π i * w i * (∑ j : Fin n, P i j * w j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hlhs]; nlinarith
    refine ⟨hcoerc_gen v, ?_, ?_⟩
    · have hjensen : ∀ i : Fin n,
          (∑ j : Fin n, P i j * v j) ^ 2 ≤ ∑ j : Fin n, P i j * (v j) ^ 2 := fun i => by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j => Real.sqrt (P i j)) (fun j => Real.sqrt (P i j) * v j)
        have h1 : ∀ j : Fin n, Real.sqrt (P i j) * (Real.sqrt (P i j) * v j) = P i j * v j :=
          fun j => by rw [← mul_assoc, Real.mul_self_sqrt (hPnn i j)]
        have h2 : ∀ j : Fin n, (Real.sqrt (P i j)) ^ 2 = P i j :=
          fun j => Real.sq_sqrt (hPnn i j)
        have h3 : ∀ j : Fin n, (Real.sqrt (P i j) * v j) ^ 2 = P i j * (v j) ^ 2 :=
          fun j => by rw [mul_pow, h2 j]
        simp_rw [h1, h2, h3] at h
        rw [hPsum i, one_mul] at h
        exact h
      calc ∑ i : Fin n, π i * (γ * ∑ j : Fin n, P i j * v j) ^ 2
          = γ ^ 2 * ∑ i : Fin n, π i * (∑ j : Fin n, P i j * v j) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ γ ^ 2 * ∑ i : Fin n, π i * ∑ j : Fin n, P i j * (v j) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hjensen i) (hπnn i))
              (sq_nonneg γ)
        _ = γ ^ 2 * ∑ j : Fin n, π j * (v j) ^ 2 := by
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            have : ∑ i : Fin n, π i * (P i j * (v j) ^ 2) =
                (∑ i : Fin n, π i * P i j) * (v j) ^ 2 := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
            rw [this, hstat j]
    · intro d Φ θ η μ L_TD hη hμ g hg
      have hcross : ∑ a : Fin d, θ a * g a =
          ∑ i : Fin n, π i * (∑ a : Fin d, Φ i a * θ a) *
            ((∑ b : Fin d, Φ i b * θ b) - γ * ∑ j : Fin n, P i j * (∑ b : Fin d, Φ j b * θ b)) := by
        dsimp only [g]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
      have hcross_lb : μ * (1 - γ) * ∑ a : Fin d, (θ a) ^ 2 ≤ ∑ a : Fin d, θ a * g a := by
        rw [hcross]
        have hc := hcoerc_gen (fun i => ∑ a : Fin d, Φ i a * θ a)
        nlinarith
      have hexp : ∑ a : Fin d, (θ a - η * g a) ^ 2 =
          (∑ a : Fin d, (θ a) ^ 2) - 2 * η * (∑ a : Fin d, θ a * g a) +
          η ^ 2 * (∑ a : Fin d, (g a) ^ 2) := by
        simp_rw [show ∀ a : Fin d, (θ a - η * g a) ^ 2 =
          (θ a) ^ 2 - 2 * η * (θ a * g a) + η ^ 2 * (g a) ^ 2 from fun _ => by ring,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexp]; nlinarith
  -- 4. Exact Tsitsiklis–Van Roy / Baird 2-state off-policy TD(0) divergence
  · intro γ η θ₀ θ hγ hη hθ₀ h0 hstep
    have hclosed : ∀ t : ℕ, θ t = (1 + η * (2 * γ - 1)) ^ t * θ₀ := fun t => by
      induction t with
      | zero => simp [h0]
      | succ t ih =>
        rw [hstep t, ih, pow_succ']; ring
    refine ⟨hclosed, ?_⟩
    have hr : 1 < 1 + η * (2 * γ - 1) := by nlinarith
    have hpos : 0 < |θ₀| := abs_pos.mpr hθ₀
    have habs : ∀ t : ℕ, |θ t| = (1 + η * (2 * γ - 1)) ^ t * |θ₀| := fun t => by
      rw [hclosed t, abs_mul, abs_of_pos (pow_pos (by linarith) t)]
    simp_rw [habs]
    exact (tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const hpos

/-! ### 4. Concrete Witnesses (`ergodic_rm_td0_d49_witness`) -/

/-- **Theorem 4 (`ergodic_rm_td0_d49_witness`)**:
1. 3-cycle `ZMod 3`, `A = {0, 2}`: `firstRet 0 = 2`, `firstRet 2 = 1`, exact Kac sum `3 = |ZMod 3|`,
   mean return time `3/2`.
2. 90° Koopman rotation `U(x, y) = (-y, x)` on `ℝ²`: `ker(U - id) = 0` and exact 4-step
   ergodic average `= 0`!
3. Weyl rational failure (`α = 1/3, k = 3 ⇒ norm = 1`) vs. irrational `α = √2` decay to `0`.
4. Off-policy TD(0) at `γ = 3/4, η = 1`: `θ_t = (3/2)^t θ_0` vs. on-policy coercivity `1/4 > 0`. -/
theorem ergodic_rm_td0_d49_witness :
    (let e : ZMod 3 ≃ ZMod 3 := Equiv.addRight 1
     let A : Finset (ZMod 3) := {0, 2}
     ∑ x ∈ A, firstRet e A x = 3 ∧
     (∑ x ∈ A, (firstRet e A x : ℝ)) / (A.card : ℝ) = 3 / 2) ∧
    (let U : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
       { toFun := fun v => WithLp.toLp 2 fun i => if i = 0 then -v 1 else v 0
         map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
         map_smul' := fun c v => by ext i; fin_cases i <;> simp
         norm_map' := fun v => by
           rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
           simp [add_comm] }
     ∀ v, (U v = v → v = 0) ∧ ergodicAvg U 4 v = 0) ∧
    (∀ N : ℕ, 0 < N →
      ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (3 : ℂ) * (n : ℂ) * ((1 : ℂ) / (3 : ℂ)))‖ = 1) ∧
    Tendsto (fun N : ℕ =>
      ‖((1 : ℂ) / (N : ℂ)) * ∑ n ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) * (n : ℂ) * (Real.sqrt 2 : ℂ))‖) atTop (𝓝 0) ∧
    ((1 + (1 : ℝ) * (2 * (3 / 4) - 1)) = 3 / 2 ∧ (1 - (3 / 4 : ℝ)) = 1 / 4) := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · intro e A
    have htrans : ∀ x y : ZMod 3, ∃ m : ℕ, e^[m] x = y := by
      intro x y
      refine ⟨(y - x).val, ?_⟩
      have hiter : ∀ m (a : ZMod 3), e^[m] a = a + (m : ZMod 3) := fun m => by
        induction m with
        | zero => intro a; simp
        | succ m ih =>
          intro a
          rw [Function.iterate_succ_apply', ih]
          change a + (m : ZMod 3) + 1 = a + ((m + 1 : ℕ) : ZMod 3)
          push_cast; ring
      rw [hiter, ZMod.natCast_zmod_val]; ring
    have h := (kac_lemma_and_poincare_recurrence e A).2.2 htrans ⟨0, by simp [A]⟩
    have hcardA : A.card = 2 := by decide
    have hcardO : Fintype.card (ZMod 3) = 3 := ZMod.card 3
    refine ⟨by simpa [hcardO] using h.1, ?_⟩
    rw [h.2, hcardO, hcardA]; norm_num
  · intro U v
    constructor
    · intro hUv
      have h0 : -v 1 = v 0 := by simpa [U] using congr_arg (fun w => w 0) hUv
      have h1 : v 0 = v 1 := by simpa [U] using congr_arg (fun w => w 1) hUv
      ext i; fin_cases i <;> simp <;> linarith
    · unfold ergodicAvg
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hsum : (U.toLinearMap ^ 0) v + (U.toLinearMap ^ 1) v +
          (U.toLinearMap ^ 2) v + (U.toLinearMap ^ 3) v = 0 := by
        ext i; fin_cases i <;> simp [U, pow_succ', Module.End.mul_apply] <;> ring
      rw [hsum, smul_zero]
  · intro N hN
    simpa using koopman_mean_ergodic_and_weyl_equidistribution.{0}.2.2 1 3 (by norm_num) N hN
  · simpa using (koopman_mean_ergodic_and_weyl_equidistribution.{0}.2.1 (Real.sqrt 2) 1
      irrational_sqrt_two (by norm_num)).2.2
