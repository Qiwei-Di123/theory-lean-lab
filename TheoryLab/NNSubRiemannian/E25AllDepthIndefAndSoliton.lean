import TheoryLab.NNSubRiemannian.E24IndefTwinCone
import TheoryLab.NNSubRiemannian.E10DeepNtkHolonomy

/-!
# E25: All-Depth Balanced Indefinite Matrix Pullback, Infinite-Depth Curvature Convergence
# (Outer `1 + sec²(2φ)` Collapse & Boundary-Layer Solitons), Unique Sign-Flip Threshold `s*`,
# and Exact `L = 2` `E22`↔`E24` Bridge

Closes every remaining open gap from E24 and unifies the entire balanced `Sym(2)` metric geometry:

1. **Universal All-Depth (ODD *AND* EVEN `L = m + 1 ≥ 1`) Real Balanced Indefinite Pullback**:
   - Define `indefBalancedChain m r φ θ : DeepWeights (m + 1) (fun _ => 2) ℝ`:
     `W_0 = ⋯ = W_{m-1} = R(θ) diag(r cos φ, r sin φ) R(θ)ᵀ`,
     `W_m = R(θ) diag(r cos φ, -r sin φ) R(θ)ᵀ`.
   - Prove `deepRealize = R(θ) diag((r cos φ)^L, -(r sin φ)^L) R(θ)ᵀ` (indefinite symmetric, `det < 0`),
     **all `L - 1` adjacent imbalances vanish identically (`deepImbalance = 0`)**,
     **exact `E05.deepNTK2 = balancedNtkOp` identification**, and
     **exact orthogonal warped-cone pullback `L (dr² + r² (dφ² + indefConeWarpSq m φ · dθ²))`**
     for **EVERY** depth `L = m + 1 ≥ 1` (removing E24's `Even m` restriction completely!).

2. **Infinite-Depth Outer Curvature Collapse (`0 < φ < π/4`)**:
   - Prove `linkCurv (indefConeWarp m) φ → 1 + sec²(2φ)` as `L → ∞` — matching E21's positive
     `SPD(2)` outer limit, so `det(P) > 0` and `det(P) < 0` become asymptotically isometric outside
     the `O(1/L)` boundary layer!

3. **Infinite-Depth Boundary-Layer Soliton Curvature Convergence (ALL `s > 0`)**:
   - Prove directly via the `α_L(t)` chain rule:
     - `linkCurv (coneWarp m) (π/4 - s/L) / L² → solitonKPlus s`,
     - `linkCurv (indefConeWarp m) (π/4 - s/L) / L² → solitonKMinus s`.

4. **Exact Sum-of-Squares Identities, Strict Positivity of `K_sol^+`, Gap & Unique Zero `s*`**:
   - `solitonKPlus s = (1/(2s) - 1/sinh(2s))² + 1/cosh²(s) > 0` for ALL `s > 0`,
   - `solitonKMinus s = (1/(2s) + 1/sinh(2s))² - 1/sinh²(s)` for ALL `s > 0`,
   - `solitonKMinus s < solitonKPlus s` strictly for ALL `s > 0`,
   - **Unique positive zero** `∃! s* > 0, solitonKMinus s* = 0`, tightened to
     `s* ∈ (15/8, 19/10)` (`κ* = e^{2s*} ∈ (42.5, 44.8)`!), with global sign trichotomy
     (`K_sol^- < 0` on `(0, s*)`, `= 0` at `s*`, `> 0` on `(s*, ∞)`).

5. **Exact `L = 2` `E22`↔`E24` Bridge & Concrete Even-Depth / Soliton Witnesses**:
   - Match `indefConeWarp 1` (`K_cone^- = -1/(2r²)`) at `r = √(2|a|)` to E22's rich limit
     `K(u_+, E₂) = -1/(4|a|)` and `R_scal = -1/(2|a|)`,
   - Concrete `L = 2` (`diag(1, -1)`) real balanced indefinite witness,
   - Soliton overshoot witness `solitonKMinus 1 < 0 < solitonKMinus 2 < solitonKMinus 3`.
-/

open scoped BigOperators Matrix

namespace TheoryLab.NNSubRiemannian

private lemma e25_hasDerivAt_sinh (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  rw [show Real.sinh = fun t => (Real.exp t - Real.exp (-t)) / 2 from funext Real.sinh_eq, Real.cosh_eq]
  exact (((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg)).div_const 2).congr_deriv (by ring)

private lemma e25_hasDerivAt_cosh (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  rw [show Real.cosh = fun t => (Real.exp t + Real.exp (-t)) / 2 from funext Real.cosh_eq, Real.sinh_eq]
  exact (((Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg)).div_const 2).congr_deriv (by ring)

private lemma e25_sinh_gt_self {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun y => Real.sinh y - y) (Real.cosh t - 1) t :=
    fun t => (e25_hasDerivAt_sinh t).sub (hasDerivAt_id t)
  rcases exists_deriv_eq_slope (fun y => Real.sinh y - y) hx
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) with ⟨c, hc, hcs⟩
  rw [(hd c).deriv, Real.sinh_zero, sub_zero, sub_zero, sub_zero] at hcs
  have hc1 : 1 < Real.cosh c := by
    rw [Real.cosh_eq]
    have he1 : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc.1
    have hmul : Real.exp c * Real.exp (-c) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [sq_pos_of_pos (sub_pos.mpr he1), Real.exp_pos (-c)]
  have hdiv : 0 < (Real.sinh x - x) / x := by linarith
  linarith [(div_pos_iff_of_pos_right hx).mp hdiv]

private lemma e25_linkCurv_sqrt {h h' : ℝ → ℝ} {φ h'' : ℝ}
    (hh_pos : 0 < h φ)
    (hd1 : ∀ᶠ x in nhds φ, HasDerivAt h (h' x) x ∧ 0 < h x)
    (hd2 : HasDerivAt h' h'' φ) :
    linkCurv (fun x => Real.sqrt (h x)) φ = (h' φ ^ 2 - 2 * h φ * h'') / (4 * h φ ^ 2) := by
  have hdev : deriv h =ᶠ[nhds φ] h' := hd1.mono fun x hx => hx.1.deriv
  exact linkCurv_sqrt_eq hh_pos
    (hd1.mono fun x hx => ⟨hx.1.deriv ▸ hx.1, hx.2⟩)
    hd1.self_of_nhds.1.deriv
    (hd2.congr_of_eventuallyEq hdev)

private lemma e25_sin_cos_pi_div_four_sub (ε : ℝ) :
    Real.cos (Real.pi / 4 - ε) = (Real.cos ε + Real.sin ε) / Real.sqrt 2 ∧
    Real.sin (Real.pi / 4 - ε) = (Real.cos ε - Real.sin ε) / Real.sqrt 2 ∧
    Real.cos (2 * (Real.pi / 4 - ε)) = Real.sin (2 * ε) := by
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hhalf : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by field_simp [hs2]; linarith [hs2_sq]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, hhalf]; field_simp [hs2]
  · rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, hhalf]; field_simp [hs2]
  · rw [show 2 * (Real.pi / 4 - ε) = Real.pi / 2 - 2 * ε by ring, Real.cos_pi_div_two_sub]

private lemma e25_tendsto_nat_pow_mul_pow_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (k : ℕ) :
    Filter.Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ k * p ^ m) Filter.atTop (nhds 0) := by
  by_cases hz : p = 0
  · subst hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    simp [zero_pow (by omega : m ≠ 0)]
  · have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hz)
    set α : ℝ := -Real.log p
    have hα_pos : 0 < α := by dsimp only [α]; linarith [Real.log_neg hpos hp1]
    have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      ((Filter.Tendsto.const_mul_atTop hα_pos tendsto_natCast_atTop_atTop).comp
        (Filter.tendsto_add_atTop_nat 1))
    have hsc := hbase.const_mul (Real.exp α / α ^ k)
    rw [mul_zero] at hsc
    refine hsc.congr fun m => ?_
    dsimp only [Function.comp_apply]
    have hα_ne : α ≠ 0 := ne_of_gt hα_pos
    have hexp_m : Real.exp (-(α * ((m + 1 : ℕ) : ℝ))) = Real.exp (-α) * p ^ m := by
      have h1 : -(α * ((m + 1 : ℕ) : ℝ)) = -α + (m : ℝ) * Real.log p := by
        dsimp only [α]; push_cast; ring
      rw [h1, Real.exp_add, Real.exp_nat_mul, Real.exp_log hpos]
    rw [hexp_m]
    have hcancel : Real.exp α * Real.exp (-α) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [mul_pow]
    have h1 : Real.exp α / α ^ k * (α ^ k * ((m + 1 : ℕ) : ℝ) ^ k * (Real.exp (-α) * p ^ m)) =
        (Real.exp α * Real.exp (-α)) * (α ^ k / α ^ k) * (((m + 1 : ℕ) : ℝ) ^ k * p ^ m) := by ring
    rw [h1, hcancel, div_self (pow_ne_zero k hα_ne), one_mul, one_mul]

/-! ### 1. Universal All-Depth (Odd & Even) Real Balanced Indefinite Matrix Pullback -/

/-- Exact balanced `L = m + 1`-layer weight chain realizing any indefinite symmetric `2×2` matrix
`R(θ) diag((r cos φ)^L, -(r sin φ)^L) R(θ)ᵀ` with zero adjacent imbalances `C_j = 0`:
`W_0 = ⋯ = W_{m-1} = R(θ) diag(r cos φ, r sin φ) R(θ)ᵀ` and
`W_m = R(θ) diag(r cos φ, -r sin φ) R(θ)ᵀ`. -/
noncomputable def indefBalancedChain (m : ℕ) (r φ θ : ℝ) :
    DeepWeights (m + 1) (fun _ => 2) ℝ :=
  fun k =>
    if k.val < m then
      rot2Mat θ * Matrix.of ![![r * Real.cos φ, 0], ![0, r * Real.sin φ]] * (rot2Mat θ)ᵀ
    else
      rot2Mat θ * Matrix.of ![![r * Real.cos φ, 0], ![0, -(r * Real.sin φ)]] * (rot2Mat θ)ᵀ

set_option maxHeartbeats 800000 in
/-- **Universal All-Depth Real Balanced Indefinite Pullback (ALL `m : ℕ`, Odd & Even `L = m + 1`)**:
1. `deepRealize (indefBalancedChain m r φ θ) = R(θ) diag((r cos φ)^L, -(r sin φ)^L) R(θ)ᵀ` (`det < 0`);
2. Every adjacent imbalance vanishes identically: `∀ j : Fin m, deepImbalance W j = 0`;
3. `deepNTK2 W U V = frobInnerN U (balancedNtkOp m S V)` where `S = R(θ) diag(r cos φ, r sin φ) R(θ)ᵀ`;
4. Pullback of `balancedMetricOp m (R θ) ![r cos φ, r sin φ]` (exact inverse of `deepNTK2 W`) along
   `(r, φ, θ)` is `L (dr² + r² (dφ² + indefConeWarpSq m φ · dθ²))`! -/
theorem indefCone_all_depth_real_matrix_pullback (m : ℕ) {r φ : ℝ} (θ : ℝ)
    (hr : 0 < r) (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    let L := m + 1
    let g : Fin 2 → ℝ := fun i => if i = 0 then r * Real.cos φ else r * Real.sin φ
    let Q := rot2Mat θ
    let S := Q * Matrix.of ![![r * Real.cos φ, 0], ![0, r * Real.sin φ]] * Qᵀ
    let W := indefBalancedChain m r φ θ
    let P := fun (r' φ' θ' : ℝ) =>
      rot2Mat θ' * Matrix.of ![![(r' * Real.cos φ') ^ L, 0], ![0, -((r' * Real.sin φ') ^ L)]] * (rot2Mat θ')ᵀ
    let dR := Q * Matrix.of ![![(L : ℝ) * r ^ m * Real.cos φ ^ L, 0],
                              ![0, -((L : ℝ) * r ^ m * Real.sin φ ^ L)]] * Qᵀ
    let dΦ := Q * Matrix.of ![![-(L : ℝ) * r ^ L * Real.cos φ ^ m * Real.sin φ, 0],
                              ![0, -((L : ℝ) * r ^ L * Real.sin φ ^ m * Real.cos φ)]] * Qᵀ
    let dΘ := Q * Matrix.of ![![0, r ^ L * (Real.cos φ ^ L + Real.sin φ ^ L)],
                              ![r ^ L * (Real.cos φ ^ L + Real.sin φ ^ L), 0]] * Qᵀ
    deepRealize W = P r φ θ ∧
    Matrix.det (P r φ θ) < 0 ∧
    (∀ j : Fin m, deepImbalance W j = 0) ∧
    (∀ U V : Matrix (Fin 2) (Fin 2) ℝ, deepNTK2 W U V = frobInnerN U (balancedNtkOp m S V)) ∧
    (∀ i j, HasDerivAt (fun x => P x φ θ i j) (dR i j) r) ∧
    (∀ i j, HasDerivAt (fun x => P r x θ i j) (dΦ i j) φ) ∧
    (∀ i j, HasDerivAt (fun x => P r φ x i j) (dΘ i j) θ) ∧
    frobInnerN dR (balancedMetricOp m Q g dR) = (L : ℝ) ∧
    frobInnerN dR (balancedMetricOp m Q g dΦ) = 0 ∧
    frobInnerN dΦ (balancedMetricOp m Q g dΦ) = (L : ℝ) * r ^ 2 ∧
    frobInnerN dR (balancedMetricOp m Q g dΘ) = 0 ∧
    frobInnerN dΦ (balancedMetricOp m Q g dΘ) = 0 ∧
    frobInnerN dΘ (balancedMetricOp m Q g dΘ) = (L : ℝ) * r ^ 2 * indefConeWarpSq m φ := by
  intro L g Q S W P dR dΦ dΘ
  have hc_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hs_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  rcases rot2Mat_orth θ with ⟨hQ1, hQ2⟩
  set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal g
  set Dneg : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 => if i = 0 then r * Real.cos φ else -(r * Real.sin φ)
  have hS_eq : S = Q * D * Qᵀ := by
    dsimp only [S, D, g]; congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hWk_lt : ∀ (k : Fin L), k.val < m → W k = Q * D * Qᵀ := fun k hk => by
    simp only [W, indefBalancedChain, hk, ↓reduceIte]; exact hS_eq
  have hWk_m : ∀ (k : Fin L), ¬ k.val < m → W k = Q * Dneg * Qᵀ := fun k hk => by
    simp only [W, indefBalancedChain, hk, ↓reduceIte]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [Dneg]
  have hconj_mul : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, (Q * A * Qᵀ) * (Q * B * Qᵀ) = Q * (A * B) * Qᵀ := fun A B => by
    calc (Q * A * Qᵀ) * (Q * B * Qᵀ)
        = Q * A * (Qᵀ * Q) * B * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (A * B) * Qᵀ := by rw [hQ2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hconj_pow : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ), (Q * A * Qᵀ) ^ k = Q * A ^ k * Qᵀ := fun A k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one]; exact hQ1.symm
    | succ k ih => rw [pow_succ, pow_succ, ih, hconj_mul]
  have hD_sym : Dᵀ = D := Matrix.diagonal_transpose _
  have hDneg_sym : Dnegᵀ = Dneg := Matrix.diagonal_transpose _
  have hDneg_sq : Dneg * Dneg = D * D := by
    ext i j; simp only [D, Dneg, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, g]
    split_ifs <;> ring
  have hS_sym : Sᵀ = S := by rw [hS_eq]; simp [Matrix.transpose_mul, hD_sym, Matrix.mul_assoc]
  have hWm_sym : ∀ k : Fin L, (W k)ᵀ = W k := fun k => by
    by_cases hk : k.val < m
    · rw [hWk_lt k hk, ← hS_eq, hS_sym]
    · rw [hWk_m k hk]; simp [Matrix.transpose_mul, hDneg_sym, Matrix.mul_assoc]
  have hW_gram : ∀ k : Fin L, W k * W k = S * S := fun k => by
    by_cases hk : k.val < m
    · rw [hWk_lt k hk, hS_eq]
    · rw [hWk_m k hk, hS_eq, hconj_mul, hconj_mul, hDneg_sq]
  -- 1. prefixProd and suffixProd exact formulas
  have hpref : ∀ (i : ℕ) (hi : i ≤ m), prefixProd W i (Nat.le_succ_of_le hi) = Q * D ^ i * Qᵀ := by
    intro i hi
    induction i with
    | zero => rw [prefixProd_zero, pow_zero, Matrix.mul_one]; exact hQ1.symm
    | succ i ih =>
      rw [prefixProd_succ, hWk_lt ⟨i, by omega⟩ hi, ih (by omega), hconj_mul, ← pow_succ']
  have hsuff : ∀ (d i : ℕ) (hi : i < L), i + d = m →
      suffixProd W i (Nat.le_of_lt hi) = Q * (Dneg * D ^ d) * Qᵀ := by
    intro d
    induction d with
    | zero =>
      intro i hi hsum
      have hi' : i = m := by omega
      rw [suffixProd_step W i hi,
        show suffixProd W (i + 1) hi = 1 by
          rw [suffixProd, dif_neg (by omega : ¬ i + 1 < L)]
          ext a b; simp [Matrix.of_apply, Matrix.one_apply, Fin.ext_iff],
        Matrix.one_mul, hWk_m ⟨i, hi⟩ (by dsimp only; omega), pow_zero, Matrix.mul_one]
    | succ d ih =>
      intro i hi hsum
      rw [suffixProd_step W i hi, ih (i + 1) (by omega) (by omega),
        hWk_lt ⟨i, hi⟩ (by dsimp only; omega), hconj_mul,
        show Dneg * D ^ d * D = Dneg * D ^ (d + 1) by rw [Matrix.mul_assoc, ← pow_succ]]
  have hP_expand : ∀ r' φ' θ' i j, P r' φ' θ' i j =
      (r' * Real.cos φ') ^ L * (rot2Mat θ' i 0 * rot2Mat θ' j 0) -
      (r' * Real.sin φ') ^ L * (rot2Mat θ' i 1 * rot2Mat θ' j 1) := by
    intro r' φ' θ' i j
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
    ring
  have hrealize : deepRealize W = P r φ θ := by
    unfold deepRealize
    rw [hsuff m 0 (by omega) (by omega)]
    dsimp only [P, Q, Dneg, D, g]
    congr 2; ext i j
    simp only [Matrix.diagonal_pow]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, L, pow_succ, mul_comm, mul_left_comm, mul_assoc]
  have hdet_neg : Matrix.det (P r φ θ) < 0 := by
    dsimp only [P]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hdetQ : Matrix.det (rot2Mat θ) * Matrix.det (rot2Mat θ) = 1 :=
      calc Matrix.det (rot2Mat θ) * Matrix.det (rot2Mat θ)
          = Matrix.det (rot2Mat θ) * Matrix.det (rot2Mat θ)ᵀ := by rw [Matrix.det_transpose]
        _ = Matrix.det (rot2Mat θ * (rot2Mat θ)ᵀ) := (Matrix.det_mul _ _).symm
        _ = 1 := by rw [hQ1, Matrix.det_one]
    have hdetD : Matrix.det (Matrix.of ![![(r * Real.cos φ) ^ L, 0], ![0, -((r * Real.sin φ) ^ L)]]) =
        -((r * Real.cos φ) ^ L * (r * Real.sin φ) ^ L) := by
      rw [Matrix.det_fin_two]; simp
    rw [hdetD]
    have hpos : 0 < (r * Real.cos φ) ^ L * (r * Real.sin φ) ^ L := by positivity
    nlinarith [hdetQ]
  have hbal : ∀ j : Fin m, deepImbalance W j = 0 := fun j => by
    unfold deepImbalance
    rw [hWm_sym, hWm_sym, hW_gram, hW_gram, sub_self]
  -- 3. `deepNTK2 = balancedNtkOp`
  have hntk : ∀ U V : Matrix (Fin 2) (Fin 2) ℝ, deepNTK2 W U V = frobInnerN U (balancedNtkOp m S V) := by
    intro U V
    rw [deepNTK2_eq_sum_trace]
    unfold balancedNtkOp frobInnerN
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hD_comm : ∀ d : ℕ, D ^ d * Dneg = Dneg * D ^ d := fun d => by
      simp only [D, Dneg, Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; ring
    have hSk : suffixProd W (k.val + 1) k.isLt * (suffixProd W (k.val + 1) k.isLt)ᵀ = (S * S) ^ (m - k.val) := by
      by_cases hkm : k.val = m
      · have hself : suffixProd W (k.val + 1) k.isLt = 1 := by
          rw [suffixProd]; rw [dif_neg (by omega : ¬ k.val + 1 < L)]
          ext a b; simp [Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
        rw [hself, hkm]; simp
      · have hlt : k.val + 1 < L := by omega
        have hd : (k.val + 1) + (m - (k.val + 1)) = m := by omega
        rw [hsuff (m - (k.val + 1)) (k.val + 1) hlt hd]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_pow, hD_sym, hDneg_sym]
        rw [hconj_mul]
        have hmid : (Dneg * D ^ (m - (k.val + 1))) * (D ^ (m - (k.val + 1)) * Dneg) =
            (D * D) ^ (m - k.val) := by
          calc Dneg * D ^ (m - (k.val + 1)) * (D ^ (m - (k.val + 1)) * Dneg)
              = Dneg * (D ^ (m - (k.val + 1)) * D ^ (m - (k.val + 1))) * Dneg := by simp only [Matrix.mul_assoc]
            _ = Dneg * Dneg * (D ^ (m - (k.val + 1)) * D ^ (m - (k.val + 1))) := by
                  rw [← pow_add, Matrix.mul_assoc, hD_comm, ← Matrix.mul_assoc]
            _ = (D * D) * (D * D) ^ (m - (k.val + 1)) := by
                  rw [hDneg_sq, ← pow_add, show (m - (k.val + 1)) + (m - (k.val + 1)) = 2 * (m - (k.val + 1)) by omega,
                    pow_mul, sq]
            _ = (D * D) ^ (m - k.val) := by
                  rw [← pow_succ', show (m - (k.val + 1)) + 1 = m - k.val by omega]
        have hmatD : Matrix.of ![![r * Real.cos φ, 0], ![0, r * Real.sin φ]] = D := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [D, g]
        rw [show Q * (D ^ (m - (k.val + 1)) * Dneg * Qᵀ) = Q * (D ^ (m - (k.val + 1)) * Dneg) * Qᵀ by
              simp only [Matrix.mul_assoc],
            hconj_mul, hmid, hmatD, hconj_mul]
        exact (hconj_pow (D * D) (m - k.val)).symm
    have hPk : (prefixProd W k.val (Nat.le_of_lt k.isLt))ᵀ * prefixProd W k.val (Nat.le_of_lt k.isLt) = (S * S) ^ k.val := by
      rw [hpref k.val (by omega)]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_pow, hD_sym]
      rw [show Q * (D ^ k.val * Qᵀ) = Q * D ^ k.val * Qᵀ by simp only [Matrix.mul_assoc],
          hconj_mul, ← pow_add, show k.val + k.val = 2 * k.val by omega, pow_mul, sq,
          hS_eq, hconj_mul]
      exact (hconj_pow (D * D) k.val).symm
    rw [hSk, hPk]; simp only [Matrix.mul_assoc]
  -- 4. Exact derivatives and pullback
  have hd_r : ∀ i j, HasDerivAt (fun x => P x φ θ i j) (dR i j) r := fun i j => by
    have h1 : HasDerivAt (fun x => (x * Real.cos φ) ^ L) ((L : ℝ) * r ^ m * Real.cos φ ^ L) r := by
      refine ((by simpa [L] using hasDerivAt_pow L r : HasDerivAt (fun x => x ^ L) ((L : ℝ) * r ^ m) r).mul_const
        (Real.cos φ ^ L)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => mul_pow x _ L)
    have h2 : HasDerivAt (fun x => (x * Real.sin φ) ^ L) ((L : ℝ) * r ^ m * Real.sin φ ^ L) r := by
      refine ((by simpa [L] using hasDerivAt_pow L r : HasDerivAt (fun x => x ^ L) ((L : ℝ) * r ^ m) r).mul_const
        (Real.sin φ ^ L)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => mul_pow x _ L)
    refine (((h1.mul_const (Q i 0 * Q j 0)).sub (h2.mul_const (Q i 1 * Q j 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => hP_expand x φ θ i j)).congr_deriv ?_
    simp only [dR, Q, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]; ring
  have hd_φ : ∀ i j, HasDerivAt (fun x => P r x θ i j) (dΦ i j) φ := fun i j => by
    have h1 : HasDerivAt (fun x => (r * Real.cos x) ^ L) (-(L : ℝ) * r ^ L * Real.cos φ ^ m * Real.sin φ) φ :=
      (((Real.hasDerivAt_cos φ).pow L).const_mul (r ^ L)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => mul_pow r _ L) |>.congr_deriv (by simp [L]; ring)
    have h2 : HasDerivAt (fun x => (r * Real.sin x) ^ L) ((L : ℝ) * r ^ L * Real.sin φ ^ m * Real.cos φ) φ :=
      (((Real.hasDerivAt_sin φ).pow L).const_mul (r ^ L)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => mul_pow r _ L) |>.congr_deriv (by simp [L]; ring)
    refine (((h1.mul_const (Q i 0 * Q j 0)).sub (h2.mul_const (Q i 1 * Q j 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => hP_expand r x θ i j)).congr_deriv ?_
    simp only [dΦ, Q, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]; ring
  have hd_r00 : HasDerivAt (fun x => rot2Mat x 0 0) (-Real.sin θ) θ := Real.hasDerivAt_cos θ
  have hd_r01 : HasDerivAt (fun x => rot2Mat x 0 1) (-Real.cos θ) θ := (Real.hasDerivAt_sin θ).neg
  have hd_r10 : HasDerivAt (fun x => rot2Mat x 1 0) (Real.cos θ) θ := Real.hasDerivAt_sin θ
  have hd_r11 : HasDerivAt (fun x => rot2Mat x 1 1) (-Real.sin θ) θ := Real.hasDerivAt_cos θ
  have hd_θ : ∀ i j, HasDerivAt (fun x => P r φ x i j) (dΘ i j) θ := fun i j => by
    fin_cases i <;> fin_cases j
    · refine ((((hd_r00.mul hd_r00).const_mul ((r * Real.cos φ) ^ L)).sub
        ((hd_r01.mul hd_r01).const_mul ((r * Real.sin φ) ^ L))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => hP_expand r φ x 0 0)).congr_deriv ?_
      rw [mul_pow, mul_pow]
      simp only [dΘ, Q, rot2Mat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · refine ((((hd_r00.mul hd_r10).const_mul ((r * Real.cos φ) ^ L)).sub
        ((hd_r01.mul hd_r11).const_mul ((r * Real.sin φ) ^ L))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => hP_expand r φ x 0 1)).congr_deriv ?_
      rw [mul_pow, mul_pow]
      simp only [dΘ, Q, rot2Mat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · refine ((((hd_r10.mul hd_r00).const_mul ((r * Real.cos φ) ^ L)).sub
        ((hd_r11.mul hd_r01).const_mul ((r * Real.sin φ) ^ L))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => hP_expand r φ x 1 0)).congr_deriv ?_
      rw [mul_pow, mul_pow]
      simp only [dΘ, Q, rot2Mat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · refine ((((hd_r10.mul hd_r10).const_mul ((r * Real.cos φ) ^ L)).sub
        ((hd_r11.mul hd_r11).const_mul ((r * Real.sin φ) ^ L))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => hP_expand r φ x 1 1)).congr_deriv ?_
      rw [mul_pow, mul_pow]
      simp only [dΘ, Q, rot2Mat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hpair : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
      frobInnerN (Q * A * Qᵀ) (balancedMetricOp m Q g (Q * B * Qᵀ)) =
      ∑ i : Fin 2, ∑ j : Fin 2, (deepK22 m (g i) (g j))⁻¹ * (A i j * B i j) := fun A B => by
    have hback : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, Qᵀ * (Q * X * Qᵀ) * Q = X := fun X => by
      calc Qᵀ * (Q * X * Qᵀ) * Q = (Qᵀ * Q) * X * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
    have hconj_ip : ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ, frobInnerN (Q * X * Qᵀ) (Q * Y * Qᵀ) = frobInnerN X Y :=
      fun X Y => by
        unfold frobInnerN
        have h1 : (Q * X * Qᵀ)ᵀ * (Q * Y * Qᵀ) = Q * (Xᵀ * Y) * Qᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
          calc Q * (Xᵀ * Qᵀ) * (Q * Y * Qᵀ)
              = Q * Xᵀ * (Qᵀ * Q) * Y * Qᵀ := by simp only [Matrix.mul_assoc]
            _ = Q * (Xᵀ * Y) * Qᵀ := by rw [hQ2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        rw [h1, Matrix.trace_mul_cycle, hQ2, Matrix.one_mul]
    unfold balancedMetricOp
    rw [hback B, hconj_ip]
    unfold frobInnerN Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hg0 : g 0 = r * Real.cos φ := rfl
  have hg1 : g 1 = r * Real.sin φ := rfl
  have hk00 : deepK22 m (g 0) (g 0) = (L : ℝ) * r ^ (2 * m) * Real.cos φ ^ (2 * m) := by
    rw [hg0, deepK22_self, mul_pow]; dsimp only [L]; ring
  have hk11 : deepK22 m (g 1) (g 1) = (L : ℝ) * r ^ (2 * m) * Real.sin φ ^ (2 * m) := by
    rw [hg1, deepK22_self, mul_pow]; dsimp only [L]; ring
  have hk01 : deepK22 m (g 0) (g 1) = r ^ (2 * m) * deepK22 m (Real.cos φ) (Real.sin φ) := by
    rw [hg0, hg1]; simp only [deepK22, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, mul_pow]
    have hpow : r ^ (2 * k.val) * r ^ (2 * (m - k.val)) = r ^ (2 * m) := by
      rw [← pow_add]; congr 1; omega
    calc r ^ (2 * k.val) * Real.cos φ ^ (2 * k.val) *
            (r ^ (2 * (m - k.val)) * Real.sin φ ^ (2 * (m - k.val)))
        = (r ^ (2 * k.val) * r ^ (2 * (m - k.val))) *
            (Real.cos φ ^ (2 * k.val) * Real.sin φ ^ (2 * (m - k.val))) := by ring
      _ = r ^ (2 * m) * (Real.cos φ ^ (2 * k.val) * Real.sin φ ^ (2 * (m - k.val))) := by rw [hpow]
  have hk10 : deepK22 m (g 1) (g 0) = r ^ (2 * m) * deepK22 m (Real.cos φ) (Real.sin φ) := by
    rw [deepK22_comm, hk01]
  have hpyth := Real.cos_sq_add_sin_sq φ
  have hL_ne : (L : ℝ) ≠ 0 := by positivity
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hc_ne : Real.cos φ ≠ 0 := ne_of_gt hc_pos
  have hs_ne : Real.sin φ ≠ 0 := ne_of_gt hs_pos
  have hK_ne : deepK22 m (Real.cos φ) (Real.sin φ) ≠ 0 := ne_of_gt (deepK22_pos m hc_pos hs_pos)
  refine ⟨hrealize, hdet_neg, hbal, hntk, hd_r, hd_φ, hd_θ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpair]; simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, zero_add, hk00, hk11]
    have hc2 : (Real.cos φ ^ L) ^ 2 = Real.cos φ ^ (2 * m) * Real.cos φ ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; dsimp only [L]; omega
    have hs2 : (Real.sin φ ^ L) ^ 2 = Real.sin φ ^ (2 * m) * Real.sin φ ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; dsimp only [L]; omega
    have hr2 : (r ^ m) ^ 2 = r ^ (2 * m) := by rw [← pow_mul]; congr 1; omega
    field_simp [hL_ne, hr_ne, hc_ne, hs_ne]; rw [hc2, hs2, hr2]
    linear_combination r ^ (2 * m) * Real.cos φ ^ (2 * m) * Real.sin φ ^ (2 * m) * hpyth
  · rw [hpair]; simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, zero_add, hk00, hk11]
    have hc2 : Real.cos φ ^ L * Real.cos φ ^ m = Real.cos φ ^ (2 * m) * Real.cos φ := by
      dsimp only [L]; rw [← pow_add, ← pow_succ]; congr 1; omega
    have hs2 : Real.sin φ ^ L * Real.sin φ ^ m = Real.sin φ ^ (2 * m) * Real.sin φ := by
      dsimp only [L]; rw [← pow_add, ← pow_succ]; congr 1; omega
    field_simp [hL_ne, hr_ne, hc_ne, hs_ne]
    rw [show -(Real.cos φ ^ L * Real.cos φ ^ m * Real.sin φ * Real.sin φ ^ (2 * m)) +
            Real.cos φ ^ (2 * m) * Real.sin φ ^ L * Real.sin φ ^ m * Real.cos φ =
          Real.cos φ ^ (2 * m) * (Real.sin φ ^ L * Real.sin φ ^ m) * Real.cos φ -
            (Real.cos φ ^ L * Real.cos φ ^ m) * Real.sin φ * Real.sin φ ^ (2 * m) by ring,
        hc2, hs2]; ring
  · rw [hpair]; simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, zero_add, hk00, hk11]
    have hr2 : (r ^ L) ^ 2 = r ^ (2 * m) * r ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; dsimp only [L]; omega
    have hc2 : (Real.cos φ ^ m) ^ 2 = Real.cos φ ^ (2 * m) := by rw [← pow_mul]; congr 1; omega
    have hs2 : (Real.sin φ ^ m) ^ 2 = Real.sin φ ^ (2 * m) := by rw [← pow_mul]; congr 1; omega
    field_simp [hL_ne, hr_ne, hc_ne, hs_ne]; rw [hr2, hc2, hs2]
    linear_combination r ^ (2 * m) * r ^ 2 * Real.cos φ ^ (2 * m) * Real.sin φ ^ (2 * m) * hpyth
  · rw [hpair]; simp [Fin.sum_univ_two]
  · rw [hpair]; simp [Fin.sum_univ_two]
  · rw [hpair]; simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hk00, hk11, hk01, hk10]
    unfold indefConeWarpSq
    have hr2 : (r ^ L) ^ 2 = r ^ (2 * m) * r ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; dsimp only [L]; omega
    field_simp [hL_ne, hr_ne, hK_ne]; rw [hr2]; dsimp only [L]; ring

/-! ### 2. Infinite-Depth Outer Curvature Collapse (`0 < φ < π/4`) -/

/-- **Infinite-Depth Outer Curvature Collapse**:
For every fixed angle `φ ∈ (0, π/4)`, `K_link^-(L, φ) → 1 + sec²(2φ)` as `L → ∞` —
matching E21's positive `SPD(2)` outer limit `cone_inf_depth_limit_and_spike`! -/
theorem indefCone_outer_curv_limit {φ : ℝ} (hφ0 : 0 < φ) (hφpi : φ < Real.pi / 4) :
    Filter.Tendsto (fun m : ℕ => linkCurv (indefConeWarp m) φ)
      Filter.atTop (nhds (1 + 1 / Real.cos (2 * φ) ^ 2)) := by
  have hc_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hs_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hc_ne : Real.cos φ ≠ 0 := ne_of_gt hc_pos
  have hc2_pos : 0 < Real.cos (2 * φ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc2_ne : Real.cos (2 * φ) ≠ 0 := ne_of_gt hc2_pos
  set p : ℝ := Real.tan φ
  have hp_pos : 0 < p := Real.tan_pos_of_pos_of_lt_pi_div_two hφ0 (by linarith)
  have hp_lt1 : p < 1 := by
    have := Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hφpi
    simpa [p, Real.tan_pi_div_four] using this
  let a : ℕ → ℝ → ℝ := fun m x => Real.tan x ^ (m + 1)
  let a' : ℕ → ℝ → ℝ := fun m x => ((m + 1 : ℕ) : ℝ) * Real.tan x ^ m / Real.cos x ^ 2
  let a'' : ℕ → ℝ → ℝ := fun m x =>
    ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * Real.tan x ^ (m - 1) / Real.cos x ^ 4 +
      2 * Real.tan x ^ (m + 1) / Real.cos x ^ 2)
  let q : ℕ → ℝ → ℝ := fun m x => (1 + a m x) / (1 - a m x)
  let q' : ℕ → ℝ → ℝ := fun m x => 2 * a' m x / (1 - a m x) ^ 2
  let q'' : ℕ → ℝ → ℝ := fun m x =>
    (2 * a'' m x * (1 - a m x) + 4 * a' m x ^ 2) / (1 - a m x) ^ 3
  let h : ℕ → ℝ → ℝ := fun m x => Real.cos (2 * x) * q m x
  let h' : ℕ → ℝ → ℝ := fun m x => -2 * Real.sin (2 * x) * q m x + Real.cos (2 * x) * q' m x
  let h'' : ℕ → ℝ → ℝ := fun m x =>
    -4 * Real.cos (2 * x) * q m x - 4 * Real.sin (2 * x) * q' m x + Real.cos (2 * x) * q'' m x
  have hKeq : ∀ m : ℕ, linkCurv (indefConeWarp m) φ =
      (h' m φ ^ 2 - 2 * h m φ * h'' m φ) / (4 * h m φ ^ 2) := fun m => by
    have hL_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hmem : Set.Ioo 0 (Real.pi / 4) ∈ nhds φ := isOpen_Ioo.mem_nhds ⟨hφ0, hφpi⟩
    have hev : indefConeWarp m =ᶠ[nhds φ] fun x => Real.sqrt (2 / ((m + 1 : ℕ) : ℝ)) * Real.sqrt (h m x) :=
      Filter.Eventually.mono hmem fun x hx => by
        have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2, Real.pi_pos]⟩
        have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
        have htx_lt1 : Real.tan x < 1 := by
          have := Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [hx.2]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx.2
          simpa [Real.tan_pi_div_four] using this
        have hdiff_ne : Real.cos x ^ (m + 1) - Real.sin x ^ (m + 1) ≠ 0 :=
          ne_of_gt (sub_pos.mpr (pow_lt_pow_left₀ (by rwa [Real.tan_eq_sin_div_cos, div_lt_one hcx] at htx_lt1)
            (le_of_lt hsx) (by omega)))
        have hsq : indefConeWarpSq m x = (2 / ((m + 1 : ℕ) : ℝ)) * h m x := by
          rw [indefConeWarpSq_eq_cos_two_mul m hx.1 hx.2]
          dsimp only [h, q, a]; rw [Real.tan_eq_sin_div_cos, div_pow]
          field_simp [ne_of_gt (pow_pos hcx (m + 1)), hdiff_ne]
        unfold indefConeWarp; rw [hsq, Real.sqrt_mul (by positivity)]
    have htan_d : ∀ x : ℝ, Real.cos x ≠ 0 → HasDerivAt Real.tan (1 / Real.cos x ^ 2) x := fun x hcx => by
      rw [show Real.tan = fun t => Real.sin t / Real.cos t from funext Real.tan_eq_sin_div_cos]
      exact ((Real.hasDerivAt_sin x).div (Real.hasDerivAt_cos x) hcx).congr_deriv
        (by rw [show Real.cos x * Real.cos x - Real.sin x * -Real.sin x = 1 by nlinarith [Real.cos_sq_add_sin_sq x]])
    have ha_d : ∀ x : ℝ, Real.cos x ≠ 0 → HasDerivAt (a m) (a' m x) x := fun x hcx =>
      ((htan_d x hcx).pow (m + 1)).congr_deriv (by dsimp only [a']; push_cast; ring)
    have ha'_d : ∀ x : ℝ, Real.cos x ≠ 0 → HasDerivAt (a' m) (a'' m x) x := fun x hcx => by
      have hnum : HasDerivAt (fun t => ((m + 1 : ℕ) : ℝ) * Real.tan t ^ m)
          (((m + 1 : ℕ) : ℝ) * ((m : ℝ) * Real.tan x ^ (m - 1) * (1 / Real.cos x ^ 2))) x :=
        ((htan_d x hcx).pow m).const_mul _
      have hden : HasDerivAt (fun t => Real.cos t ^ 2) (2 * Real.cos x * -Real.sin x) x := by
        simpa [mul_comm, mul_assoc] using (Real.hasDerivAt_cos x).pow 2
      exact (hnum.div hden (pow_ne_zero 2 hcx)).congr_deriv (by
        dsimp only [a'', Pi.pow_apply]
        cases m with
        | zero => simp [Real.tan_eq_sin_div_cos]; field_simp [hcx]; first | done | ring
        | succ k =>
          simp only [Nat.add_sub_cancel]
          rw [show Real.tan x ^ (k + 1) = Real.tan x ^ k * Real.tan x by rw [pow_succ],
              show Real.tan x ^ (k + 2) = Real.tan x ^ k * Real.tan x * Real.tan x by rw [pow_succ, pow_succ],
              Real.tan_eq_sin_div_cos]
          field_simp [hcx]; ring)
    have h1ma_ne : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), 1 - a m x ≠ 0 := fun x hx => by
      have htx_nn : 0 ≤ Real.tan x := le_of_lt (Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 (by linarith [hx.2]))
      have htx_lt1 : Real.tan x < 1 := by
        have := Real.strictMonoOn_tan ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx.2
        simpa [Real.tan_pi_div_four] using this
      exact ne_of_gt (sub_pos.mpr (pow_lt_one₀ htx_nn htx_lt1 (by omega)))
    have hq_d : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), HasDerivAt (q m) (q' m x) x := fun x hx => by
      have hcx : Real.cos x ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2, Real.pi_pos]⟩)
      have hne := h1ma_ne x hx
      refine (((ha_d x hcx).const_add 1).div ((hasDerivAt_const x 1).sub (ha_d x hcx)) hne).congr_deriv ?_
      change (a' m x * (1 - a m x) - (1 + a m x) * (0 - a' m x)) / (1 - a m x) ^ 2 = 2 * a' m x / (1 - a m x) ^ 2
      field_simp [hne]; ring
    have hq'_d : HasDerivAt (q' m) (q'' m φ) φ := by
      have hne := h1ma_ne φ ⟨hφ0, hφpi⟩
      have hden : HasDerivAt (fun t => (1 - a m t) ^ 2) (2 * (1 - a m φ) * (-a' m φ)) φ := by
        simpa [mul_comm, mul_assoc] using ((hasDerivAt_const φ 1).sub (ha_d φ hc_ne)).pow 2
      exact (((ha'_d φ hc_ne).const_mul 2).div hden (pow_ne_zero 2 hne)).congr_deriv
        (by dsimp only [q'', Pi.pow_apply]; field_simp [hne]; ring)
    have hh_d : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), HasDerivAt (h m) (h' m x) x := fun x hx => by
      have hc2d : HasDerivAt (fun t => Real.cos (2 * t)) (-2 * Real.sin (2 * x)) x :=
        ((Real.hasDerivAt_cos (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
      exact (hc2d.mul (hq_d x hx)).congr_deriv (by dsimp only [h'])
    have hh'_d : HasDerivAt (h' m) (h'' m φ) φ := by
      have hs2d : HasDerivAt (fun t => Real.sin (2 * t)) (2 * Real.cos (2 * φ)) φ :=
        ((Real.hasDerivAt_sin (2 * φ)).comp φ ((hasDerivAt_id φ).const_mul 2)).congr_deriv (by ring)
      have hc2d : HasDerivAt (fun t => Real.cos (2 * t)) (-2 * Real.sin (2 * φ)) φ :=
        ((Real.hasDerivAt_cos (2 * φ)).comp φ ((hasDerivAt_id φ).const_mul 2)).congr_deriv (by ring)
      exact (((hs2d.const_mul (-2)).mul (hq_d φ ⟨hφ0, hφpi⟩)).add (hc2d.mul hq'_d)).congr_deriv
        (by dsimp only [h'']; ring)
    have hd1 : ∀ᶠ x in nhds φ, HasDerivAt (h m) (h' m x) x ∧ 0 < h m x := by
      filter_upwards [hmem] with x hx
      refine ⟨hh_d x hx, ?_⟩
      have hc2x : 0 < Real.cos (2 * x) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
      have htx_nn : 0 ≤ Real.tan x := le_of_lt (Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 (by linarith [hx.2]))
      have htx_lt1 : Real.tan x < 1 := by
        have := Real.strictMonoOn_tan ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx.2
        simpa [Real.tan_pi_div_four] using this
      dsimp only [h, q, a]
      exact mul_pos hc2x (div_pos (by positivity) (sub_pos.mpr (pow_lt_one₀ htx_nn htx_lt1 (by omega))))
    have hsc : linkCurv (indefConeWarp m) φ = linkCurv (fun x => Real.sqrt (h m x)) φ := by
      have hc_ne_sc : Real.sqrt (2 / ((m + 1 : ℕ) : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hd_sqrt : ∀ᶠ x in nhds φ,
          HasDerivAt (fun y => Real.sqrt (h m y)) (h' m x / (2 * Real.sqrt (h m x))) x :=
        hd1.mono fun x hx => hx.1.sqrt (ne_of_gt hx.2)
      have hd1_ev : deriv (indefConeWarp m) =ᶠ[nhds φ]
          fun x => Real.sqrt (2 / ((m + 1 : ℕ) : ℝ)) * (h' m x / (2 * Real.sqrt (h m x))) := by
        filter_upwards [hev.deriv, hd_sqrt] with x hx1 hx2
        rw [hx1, (hx2.const_mul (Real.sqrt (2 / ((m + 1 : ℕ) : ℝ)))).deriv]
      have hd1_sq : deriv (fun y => Real.sqrt (h m y)) =ᶠ[nhds φ]
          fun x => h' m x / (2 * Real.sqrt (h m x)) :=
        hd_sqrt.mono fun x hx => hx.deriv
      have hhpos_φ : 0 < h m φ := hd1.self_of_nhds.2
      have hd2_sq : DifferentiableAt ℝ (fun x => h' m x / (2 * Real.sqrt (h m x))) φ :=
        (hh'_d.div ((hd1.self_of_nhds.1.sqrt (ne_of_gt hhpos_φ)).const_mul 2)
          (by positivity)).differentiableAt
      have hd2 : deriv (deriv (indefConeWarp m)) φ =
          Real.sqrt (2 / ((m + 1 : ℕ) : ℝ)) * deriv (deriv (fun y => Real.sqrt (h m y))) φ := by
        rw [hd1_ev.deriv_eq, hd1_sq.deriv_eq, deriv_const_mul _ hd2_sq]
      unfold linkCurv; rw [hd2, hev.self_of_nhds]; field_simp [hc_ne_sc]
    rw [hsc]
    exact e25_linkCurv_sqrt hd1.self_of_nhds.2 hd1 hh'_d
  -- Limits of `a, a', a'' → 0`, `q → 1`, `q', q'' → 0`
  have ha_lim : Filter.Tendsto (fun m => a m φ) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hp_pos) hp_lt1).comp (Filter.tendsto_add_atTop_nat 1)
  have ha'_lim : Filter.Tendsto (fun m => a' m φ) Filter.atTop (nhds 0) := by
    have ht := (e25_tendsto_nat_pow_mul_pow_zero (le_of_lt hp_pos) hp_lt1 1).div_const (Real.cos φ ^ 2)
    rw [zero_div] at ht
    exact ht.congr fun m => by dsimp only [a', p]; ring
  have ha''_lim : Filter.Tendsto (fun m => a'' m φ) Filter.atTop (nhds 0) := by
    have hL2 := e25_tendsto_nat_pow_mul_pow_zero (le_of_lt hp_pos) hp_lt1 2
    have hL1 := e25_tendsto_nat_pow_mul_pow_zero (le_of_lt hp_pos) hp_lt1 1
    have hhi : Filter.Tendsto (fun m : ℕ =>
        ((m + 1 : ℕ) : ℝ) ^ 2 * p ^ m * (1 / (p * Real.cos φ ^ 4)) +
        ((m + 1 : ℕ) : ℝ) ^ 1 * p ^ m * (2 * p / Real.cos φ ^ 2)) Filter.atTop (nhds 0) := by
      have ht := (hL2.mul_const (1 / (p * Real.cos φ ^ 4))).add (hL1.mul_const (2 * p / Real.cos φ ^ 2))
      simpa only [zero_mul, add_zero] using ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Filter.Eventually.of_forall fun m => by dsimp only [a'']; have : 0 ≤ Real.tan φ := le_of_lt hp_pos; positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    dsimp only [a'', p]
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 1)
    have hp_prev : p ^ (m - 1) = p ^ m / p := by
      have : p ^ m = p ^ (m - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hm]
      rw [this]; field_simp [ne_of_gt hp_pos]
    have ht1 : ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * p ^ (m - 1) / Real.cos φ ^ 4) ≤
        ((m + 1 : ℕ) : ℝ) ^ 2 * p ^ m * (1 / (p * Real.cos φ ^ 4)) := by
      rw [hp_prev]
      have hsub : (m : ℝ) * (p ^ m / p) / Real.cos φ ^ 4 ≤
          ((m + 1 : ℕ) : ℝ) * (p ^ m / p) / Real.cos φ ^ 4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le (by positivity)) (by positivity)
      calc ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * (p ^ m / p) / Real.cos φ ^ 4)
          ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * (p ^ m / p) / Real.cos φ ^ 4) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = ((m + 1 : ℕ) : ℝ) ^ 2 * p ^ m * (1 / (p * Real.cos φ ^ 4)) := by
            field_simp [ne_of_gt hp_pos, hc_ne]
    have ht2 : ((m + 1 : ℕ) : ℝ) * (2 * p ^ (m + 1) / Real.cos φ ^ 2) =
        ((m + 1 : ℕ) : ℝ) ^ 1 * p ^ m * (2 * p / Real.cos φ ^ 2) := by
      rw [pow_succ, pow_one]; ring
    linarith [ht1, ht2]
  have hq_lim : Filter.Tendsto (fun m => q m φ) Filter.atTop (nhds 1) := by
    have ht := (ha_lim.const_add 1).div ((tendsto_const_nhds (x := (1 : ℝ))).sub ha_lim) (by norm_num)
    simpa [q] using ht
  have hq'_lim : Filter.Tendsto (fun m => q' m φ) Filter.atTop (nhds 0) := by
    have ht := (ha'_lim.const_mul 2).div (((tendsto_const_nhds (x := (1 : ℝ))).sub ha_lim).pow 2) (by norm_num)
    simpa [q'] using ht
  have hq''_lim : Filter.Tendsto (fun m => q'' m φ) Filter.atTop (nhds 0) := by
    have hnum := ((ha''_lim.const_mul 2).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub ha_lim)).add
      ((ha'_lim.pow 2).const_mul 4)
    have hden := ((tendsto_const_nhds (x := (1 : ℝ))).sub ha_lim).pow 3
    simpa [q''] using hnum.div hden (by norm_num)
  have hh_lim : Filter.Tendsto (fun m => h m φ) Filter.atTop (nhds (Real.cos (2 * φ))) := by
    simpa [h] using hq_lim.const_mul (Real.cos (2 * φ))
  have hh'_lim : Filter.Tendsto (fun m => h' m φ) Filter.atTop (nhds (-2 * Real.sin (2 * φ))) := by
    simpa [h'] using (hq_lim.const_mul (-2 * Real.sin (2 * φ))).add (hq'_lim.const_mul (Real.cos (2 * φ)))
  have hh''_lim : Filter.Tendsto (fun m => h'' m φ) Filter.atTop (nhds (-4 * Real.cos (2 * φ))) := by
    simpa [h''] using ((hq_lim.const_mul (-4 * Real.cos (2 * φ))).sub
      (hq'_lim.const_mul (4 * Real.sin (2 * φ)))).add (hq''_lim.const_mul (Real.cos (2 * φ)))
  have hdiv := ((hh'_lim.pow 2).sub ((hh_lim.const_mul 2).mul hh''_lim)).div
    ((hh_lim.pow 2).const_mul 4) (by positivity)
  have hval : ((-2 * Real.sin (2 * φ)) ^ 2 - 2 * Real.cos (2 * φ) * (-4 * Real.cos (2 * φ))) /
      (4 * Real.cos (2 * φ) ^ 2) = 1 + 1 / Real.cos (2 * φ) ^ 2 := by
    field_simp [hc2_ne]
    linear_combination 4 * Real.cos_sq_add_sin_sq (2 * φ)
  rw [hval] at hdiv
  exact hdiv.congr fun m => (hKeq m).symm

/-! ### 3. Infinite-Depth Boundary-Layer Soliton Curvature Convergence -/

private lemma e25_soliton_plus_alg {s : ℝ} (hs : 0 < s) :
    let g := s * Real.tanh s
    let g' := Real.tanh s + s / Real.cosh s ^ 2
    let g'' := 2 / Real.cosh s ^ 2 - 2 * s * Real.sinh s / Real.cosh s ^ 3
    (g' ^ 2 - 2 * g * g'') / (4 * g ^ 2) = solitonKPlus s := by
  intro g g' g''
  have hsh_pos : 0 < Real.sinh s := lt_trans hs (e25_sinh_gt_self hs)
  have hch_pos : 0 < Real.cosh s := Real.cosh_pos s
  have hsh_ne : Real.sinh s ≠ 0 := ne_of_gt hsh_pos
  have hch_ne : Real.cosh s ≠ 0 := ne_of_gt hch_pos
  have hsinh2 : Real.sinh (2 * s) = 2 * Real.sinh s * Real.cosh s := Real.sinh_two_mul s
  have hcosh2 : Real.cosh (2 * s) = Real.cosh s ^ 2 + Real.sinh s ^ 2 := by
    rw [Real.cosh_eq, Real.sinh_eq, Real.cosh_eq, show (2 : ℝ) * s = s + s by ring,
      show -(s + s) = (-s) + (-s) by ring, Real.exp_add, Real.exp_add]; ring
  dsimp only [g, g', g'', solitonKPlus]
  rw [Real.tanh_eq_sinh_div_cosh, hsinh2, hcosh2]
  field_simp [ne_of_gt hs, hch_ne, hsh_ne]
  have hcs : Real.cosh s ^ 2 = Real.sinh s ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq s]
  ring_nf; try simp only [hcs]; ring

private lemma e25_soliton_minus_alg {s : ℝ} (hs : 0 < s) :
    let h := s * (Real.cosh s / Real.sinh s)
    let h' := Real.cosh s / Real.sinh s - s / Real.sinh s ^ 2
    let h'' := -2 / Real.sinh s ^ 2 + 2 * s * Real.cosh s / Real.sinh s ^ 3
    (h' ^ 2 - 2 * h * h'') / (4 * h ^ 2) = solitonKMinus s := by
  intro h h' h''
  have hsh_pos : 0 < Real.sinh s := lt_trans hs (e25_sinh_gt_self hs)
  have hch_pos : 0 < Real.cosh s := Real.cosh_pos s
  have hsh_ne : Real.sinh s ≠ 0 := ne_of_gt hsh_pos
  have hch_ne : Real.cosh s ≠ 0 := ne_of_gt hch_pos
  have hsinh2 : Real.sinh (2 * s) = 2 * Real.sinh s * Real.cosh s := Real.sinh_two_mul s
  have hcosh2 : Real.cosh (2 * s) = Real.cosh s ^ 2 + Real.sinh s ^ 2 := by
    rw [Real.cosh_eq, Real.sinh_eq, Real.cosh_eq, show (2 : ℝ) * s = s + s by ring,
      show -(s + s) = (-s) + (-s) by ring, Real.exp_add, Real.exp_add]; ring
  dsimp only [h, h', h'', solitonKMinus]
  rw [hsinh2, hcosh2]
  field_simp [ne_of_gt hs, hch_ne, hsh_ne]
  have hcs : Real.cosh s ^ 2 = Real.sinh s ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq s]
  ring_nf; try simp only [hcs]; ring

set_option maxHeartbeats 800000 in
/-- **Boundary-Layer Soliton Curvature Convergence (ALL `s > 0`)**:
Along `φ_L(s) = π/4 - s/L`:
1. `K_link^+(L, φ_L(s)) / L² → solitonKPlus s`,
2. `K_link^-(L, φ_L(s)) / L² → solitonKMinus s`. -/
theorem boundary_layer_curv_convergence {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (fun m : ℕ =>
      linkCurv (coneWarp m) (Real.pi / 4 - s / ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ 2)
      Filter.atTop (nhds (solitonKPlus s)) ∧
    Filter.Tendsto (fun m : ℕ =>
      linkCurv (indefConeWarp m) (Real.pi / 4 - s / ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ 2)
      Filter.atTop (nhds (solitonKMinus s)) := by
  let u : ℕ → ℝ → ℝ := fun m t =>
    let L : ℝ := ((m + 1 : ℕ) : ℝ); (L / 2) * Real.sin (2 * (t / L))
  let u' : ℕ → ℝ → ℝ := fun m t =>
    let L : ℝ := ((m + 1 : ℕ) : ℝ); Real.cos (2 * (t / L))
  let u'' : ℕ → ℝ → ℝ := fun m t =>
    let L : ℝ := ((m + 1 : ℕ) : ℝ); -(2 / L) * Real.sin (2 * (t / L))
  let α : ℕ → ℝ → ℝ := fun m t =>
    let L : ℝ := ((m + 1 : ℕ) : ℝ)
    (L / 2) * Real.log ((Real.cos (t / L) + Real.sin (t / L)) / (Real.cos (t / L) - Real.sin (t / L)))
  let α' : ℕ → ℝ → ℝ := fun m t =>
    let L : ℝ := ((m + 1 : ℕ) : ℝ); 1 / Real.cos (2 * (t / L))
  let α'' : ℕ → ℝ → ℝ := fun m t =>
    let L : ℝ := ((m + 1 : ℕ) : ℝ); (2 / L) * Real.sin (2 * (t / L)) / Real.cos (2 * (t / L)) ^ 2
  have hL_pos : ∀ m : ℕ, (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := fun m => by positivity
  have hα_d : ∀ (m : ℕ) (t : ℝ), 0 < t → t / ((m + 1 : ℕ) : ℝ) < Real.pi / 4 →
      HasDerivAt (α m) (α' m t) t := fun m t ht hxlt => by
    set L : ℝ := ((m + 1 : ℕ) : ℝ)
    set x := t / L
    have hx_pos : 0 < x := by positivity
    have hap : 0 < Real.cos x + Real.sin x := by
      have hcp : 0 < Real.cos (Real.pi / 4 - x) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hxlt, Real.pi_pos], by linarith [hx_pos, Real.pi_pos]⟩
      rwa [(e25_sin_cos_pi_div_four_sub x).1, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))] at hcp
    have hbp : 0 < Real.cos x - Real.sin x := by
      have hsp : 0 < Real.sin (Real.pi / 4 - x) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hxlt]) (by linarith [hx_pos, Real.pi_pos])
      rwa [(e25_sin_cos_pi_div_four_sub x).2.1, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))] at hsp
    have hq_d : HasDerivAt (fun y => (Real.cos y + Real.sin y) / (Real.cos y - Real.sin y))
        (2 / (Real.cos x - Real.sin x) ^ 2) x :=
      (((Real.hasDerivAt_cos x).add (Real.hasDerivAt_sin x)).div
        ((Real.hasDerivAt_cos x).sub (Real.hasDerivAt_sin x)) (ne_of_gt hbp)).congr_deriv
        (by dsimp only [Pi.sub_apply, Pi.add_apply]; field_simp [ne_of_gt hbp]; linear_combination 2 * Real.cos_sq_add_sin_sq x)
    have hF_d : HasDerivAt (fun y => (1 / 2 : ℝ) * Real.log ((Real.cos y + Real.sin y) / (Real.cos y - Real.sin y)))
        (1 / Real.cos (2 * x)) x :=
      ((hq_d.log (ne_of_gt (div_pos hap hbp))).const_mul (1 / 2 : ℝ)).congr_deriv (by
        rw [Real.cos_two_mul', show Real.cos x ^ 2 - Real.sin x ^ 2 = (Real.cos x - Real.sin x) * (Real.cos x + Real.sin x) by ring]
        field_simp [ne_of_gt hap, ne_of_gt hbp])
    have hdiv_d : HasDerivAt (fun y => y / L) (1 / L) t := (hasDerivAt_id t).div_const L
    exact ((hF_d.comp t hdiv_d).const_mul L).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by dsimp only [α, Function.comp_apply, L]; ring)
      |>.congr_deriv (by dsimp only [α', x, L]; field_simp [ne_of_gt (hL_pos m)])
  have hα'_d : ∀ (m : ℕ) (t : ℝ), 0 < t → t / ((m + 1 : ℕ) : ℝ) < Real.pi / 4 →
      HasDerivAt (α' m) (α'' m t) t := fun m t ht hxlt => by
    set L : ℝ := ((m + 1 : ℕ) : ℝ)
    have hx_pos : 0 < t / L := by positivity
    have hc2_ne : Real.cos (2 * (t / L)) ≠ 0 :=
      ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx_pos, Real.pi_pos], by linarith [hxlt]⟩)
    have hlin_d : HasDerivAt (fun y => 2 * (y / L)) (2 / L) t :=
      (((hasDerivAt_id t).div_const L).const_mul 2).congr_deriv (by ring)
    have hc_d : HasDerivAt (fun y => Real.cos (2 * (y / L))) (-(2 / L) * Real.sin (2 * (t / L))) t := by
      have hc0 := (Real.hasDerivAt_cos (2 * (t / L))).comp (h₂ := Real.cos) t hlin_d
      rw [Function.comp_def] at hc0
      exact hc0.congr_deriv (by ring)
    exact ((hasDerivAt_const t (1 : ℝ)).div hc_d hc2_ne).congr_deriv
      (by dsimp only [α'', L]; field_simp [hc2_ne]; first | done | ring)
  have hu_d : ∀ (m : ℕ) (t : ℝ), HasDerivAt (u m) (u' m t) t := fun m t => by
    set L : ℝ := ((m + 1 : ℕ) : ℝ)
    have hlin_d : HasDerivAt (fun y => 2 * (y / L)) (2 / L) t :=
      (((hasDerivAt_id t).div_const L).const_mul 2).congr_deriv (by ring)
    have hs_d : HasDerivAt (fun y => Real.sin (2 * (y / L))) ((2 / L) * Real.cos (2 * (t / L))) t := by
      have hs0 := (Real.hasDerivAt_sin (2 * (t / L))).comp (h₂ := Real.sin) t hlin_d
      rw [Function.comp_def] at hs0
      exact hs0.congr_deriv (by ring)
    exact (hs_d.const_mul (L / 2)).congr_deriv (by dsimp only [u', L]; field_simp [ne_of_gt (hL_pos m)])
  have hu'_d : ∀ (m : ℕ) (t : ℝ), HasDerivAt (u' m) (u'' m t) t := fun m t => by
    set L : ℝ := ((m + 1 : ℕ) : ℝ)
    have hlin_d : HasDerivAt (fun y => 2 * (y / L)) (2 / L) t :=
      (((hasDerivAt_id t).div_const L).const_mul 2).congr_deriv (by ring)
    have hc0 := (Real.hasDerivAt_cos (2 * (t / L))).comp (h₂ := Real.cos) t hlin_d
    rw [Function.comp_def] at hc0
    exact hc0.congr_deriv (by dsimp only [u'', L]; ring)
  -- Limits at fixed `s > 0`
  have harg_lim : Filter.Tendsto (fun m : ℕ => 2 * (s / ((m + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := s)).div_atTop
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).const_mul 2
  have hc2_lim : Filter.Tendsto (fun m : ℕ => Real.cos (2 * (s / ((m + 1 : ℕ) : ℝ)))) Filter.atTop (nhds 1) := by
    simpa using Real.continuous_cos.continuousAt.tendsto.comp harg_lim
  have hs2_lim : Filter.Tendsto (fun m : ℕ => Real.sin (2 * (s / ((m + 1 : ℕ) : ℝ)))) Filter.atTop (nhds 0) := by
    simpa using Real.continuous_sin.continuousAt.tendsto.comp harg_lim
  have hinvL_lim : Filter.Tendsto (fun m : ℕ => 2 / ((m + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have hu_lim : Filter.Tendsto (fun m => u m s) Filter.atTop (nhds s) := by
    have hinv : Filter.Tendsto (fun m : ℕ => 2 * (s / ((m + 1 : ℕ) : ℝ))) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg_lim
        (Filter.Eventually.of_forall fun m => by change 0 < 2 * (s / ((m + 1 : ℕ) : ℝ)); positivity)
    have hsin_slope : Filter.Tendsto (fun x : ℝ => Real.sin x / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have ht := (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
      rw [Real.cos_zero] at ht
      exact ht.congr fun x => by rw [zero_add, Real.sin_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]
    have ht := (hsin_slope.comp hinv).const_mul s
    rw [mul_one] at ht
    exact ht.congr fun m => by dsimp only [Function.comp_apply, u]; field_simp [ne_of_gt (hL_pos m), ne_of_gt hs]
  have hu'_lim : Filter.Tendsto (fun m => u' m s) Filter.atTop (nhds 1) := hc2_lim
  have hu''_lim : Filter.Tendsto (fun m => u'' m s) Filter.atTop (nhds 0) := by
    simpa [u''] using hinvL_lim.neg.mul hs2_lim
  have hα_lim : Filter.Tendsto (fun m => α m s) Filter.atTop (nhds s) := by
    have hcos_div : Filter.Tendsto (fun m : ℕ => s / Real.cos (2 * (s / ((m + 1 : ℕ) : ℝ)))) Filter.atTop (nhds s) := by
      simpa using (tendsto_const_nhds (x := s)).div hc2_lim (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcos_div ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (4 * s / Real.pi))] with m hm
      set L : ℝ := ((m + 1 : ℕ) : ℝ)
      have hx_lt : s / L < Real.pi / 4 := by
        have h1 : 4 * s / Real.pi < L := lt_of_le_of_lt (Nat.le_ceil _) (by dsimp only [L]; exact_mod_cast (Nat.lt_succ_of_lt hm))
        have h2 : 4 * s < L * Real.pi := (div_lt_iff₀ Real.pi_pos).mp h1
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h0d : HasDerivAt (α m) 1 0 := by
        have hF0 : HasDerivAt (fun y => (1 / 2 : ℝ) * Real.log ((Real.cos y + Real.sin y) / (Real.cos y - Real.sin y))) 1 (0 / L) := by
          rw [zero_div]
          have hq0 : HasDerivAt (fun y => (Real.cos y + Real.sin y) / (Real.cos y - Real.sin y)) 2 0 :=
            (((Real.hasDerivAt_cos 0).add (Real.hasDerivAt_sin 0)).div
              ((Real.hasDerivAt_cos 0).sub (Real.hasDerivAt_sin 0)) (by norm_num)).congr_deriv (by norm_num)
          exact ((hq0.log (by norm_num)).const_mul (1 / 2 : ℝ)).congr_deriv (by norm_num)
        have hdiv0 : HasDerivAt (fun y => y / L) (1 / L) 0 := (hasDerivAt_id 0).div_const L
        have hLne : L ≠ 0 := ne_of_gt (hL_pos m)
        exact ((hF0.comp 0 hdiv0).const_mul L).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => by dsimp only [α, Function.comp_apply, L]; ring)
          |>.congr_deriv (by field_simp [hLne])
      rcases exists_deriv_eq_slope (α m) hs
        (fun t ht => by
          by_cases ht0 : t = 0
          · subst ht0; exact h0d.continuousAt.continuousWithinAt
          · exact (hα_d m t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (lt_of_le_of_lt (div_le_div_of_nonneg_right ht.2 (le_of_lt (hL_pos m))) hx_lt)).continuousAt.continuousWithinAt)
        (fun t ht => (hα_d m t ht.1 (lt_of_lt_of_le (div_lt_div_of_pos_right ht.2 (hL_pos m)) (le_of_lt hx_lt))).differentiableAt.differentiableWithinAt)
        with ⟨c, hc, hcs⟩
      rw [(hα_d m c hc.1 (lt_trans (div_lt_div_of_pos_right hc.2 (hL_pos m)) hx_lt)).deriv] at hcs
      have hα0 : α m 0 = 0 := by simp [α]
      rw [hα0, sub_zero, sub_zero] at hcs
      have hcL_pos : 0 < c / L := div_pos hc.1 (hL_pos m)
      have hcp : 0 < Real.cos (2 * (c / L)) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hcL_pos, Real.pi_pos],
         by linarith [lt_trans (div_lt_div_of_pos_right hc.2 (hL_pos m)) hx_lt]⟩
      have hge1 : 1 ≤ α' m c := by dsimp only [α']; exact (one_le_div hcp).mpr (Real.cos_le_one _)
      have : 1 ≤ α m s / s := le_trans hge1 (le_of_eq hcs)
      rwa [one_le_div hs] at this
    · filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (4 * s / Real.pi))] with m hm
      set L : ℝ := ((m + 1 : ℕ) : ℝ)
      have hx_lt : s / L < Real.pi / 4 := by
        have h1 : 4 * s / Real.pi < L := lt_of_le_of_lt (Nat.le_ceil _) (by dsimp only [L]; exact_mod_cast (Nat.lt_succ_of_lt hm))
        have h2 : 4 * s < L * Real.pi := (div_lt_iff₀ Real.pi_pos).mp h1
        rw [div_lt_div_iff₀ (hL_pos m) (by norm_num)]; linarith
      have h0d : HasDerivAt (α m) 1 0 := by
        have hF0 : HasDerivAt (fun y => (1 / 2 : ℝ) * Real.log ((Real.cos y + Real.sin y) / (Real.cos y - Real.sin y))) 1 (0 / L) := by
          rw [zero_div]
          have hq0 : HasDerivAt (fun y => (Real.cos y + Real.sin y) / (Real.cos y - Real.sin y)) 2 0 :=
            (((Real.hasDerivAt_cos 0).add (Real.hasDerivAt_sin 0)).div
              ((Real.hasDerivAt_cos 0).sub (Real.hasDerivAt_sin 0)) (by norm_num)).congr_deriv (by norm_num)
          exact ((hq0.log (by norm_num)).const_mul (1 / 2 : ℝ)).congr_deriv (by norm_num)
        have hdiv0 : HasDerivAt (fun y => y / L) (1 / L) 0 := (hasDerivAt_id 0).div_const L
        have hLne : L ≠ 0 := ne_of_gt (hL_pos m)
        exact ((hF0.comp 0 hdiv0).const_mul L).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => by dsimp only [α, Function.comp_apply, L]; ring)
          |>.congr_deriv (by field_simp [hLne])
      rcases exists_deriv_eq_slope (α m) hs
        (fun t ht => by
          by_cases ht0 : t = 0
          · subst ht0; exact h0d.continuousAt.continuousWithinAt
          · exact (hα_d m t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (lt_of_le_of_lt (div_le_div_of_nonneg_right ht.2 (le_of_lt (hL_pos m))) hx_lt)).continuousAt.continuousWithinAt)
        (fun t ht => (hα_d m t ht.1 (lt_of_lt_of_le (div_lt_div_of_pos_right ht.2 (hL_pos m)) (le_of_lt hx_lt))).differentiableAt.differentiableWithinAt)
        with ⟨c, hc, hcs⟩
      rw [(hα_d m c hc.1 (lt_trans (div_lt_div_of_pos_right hc.2 (hL_pos m)) hx_lt)).deriv] at hcs
      have hα0 : α m 0 = 0 := by simp [α]
      rw [hα0, sub_zero, sub_zero] at hcs
      have hcL_pos : 0 < c / L := div_pos hc.1 (hL_pos m)
      have hsL_pos : 0 < s / L := div_pos hs (hL_pos m)
      have hc_lt : c / L < s / L := div_lt_div_of_pos_right hc.2 (hL_pos m)
      have hclb : Real.cos (2 * (s / L)) ≤ Real.cos (2 * (c / L)) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hcL_pos], by linarith [hc_lt, hx_lt, Real.pi_pos]⟩
          ⟨by linarith [hsL_pos], by linarith [hx_lt, Real.pi_pos]⟩ (by linarith)
      have hcx_pos : 0 < Real.cos (2 * (s / L)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hsL_pos, Real.pi_pos], by linarith [hx_lt]⟩
      have hle : α' m c ≤ 1 / Real.cos (2 * (s / L)) :=
        div_le_div_of_nonneg_left (by norm_num) hcx_pos hclb
      have hraw : α m s / s ≤ 1 / Real.cos (2 * (s / L)) := le_trans (le_of_eq hcs.symm) hle
      have := (div_le_iff₀ hs).mp hraw; linarith [show 1 / Real.cos (2 * (s / L)) * s = s / Real.cos (2 * (s / L)) by ring]
  have hα'_lim : Filter.Tendsto (fun m => α' m s) Filter.atTop (nhds 1) := by
    simpa [α', one_div] using hc2_lim.inv₀ (by norm_num)
  have hα''_lim : Filter.Tendsto (fun m => α'' m s) Filter.atTop (nhds 0) := by
    simpa [α''] using (hinvL_lim.mul hs2_lim).div (hc2_lim.pow 2) (by norm_num)
  have hsh_lim : Filter.Tendsto (fun m => Real.sinh (α m s)) Filter.atTop (nhds (Real.sinh s)) :=
    Real.continuous_sinh.continuousAt.tendsto.comp hα_lim
  have hch_lim : Filter.Tendsto (fun m => Real.cosh (α m s)) Filter.atTop (nhds (Real.cosh s)) :=
    Real.continuous_cosh.continuousAt.tendsto.comp hα_lim
  have hsh_pos : 0 < Real.sinh s := lt_trans hs (e25_sinh_gt_self hs)
  have hch_pos : 0 < Real.cosh s := Real.cosh_pos s
  have hsh_ne : Real.sinh s ≠ 0 := ne_of_gt hsh_pos
  have hch_ne : Real.cosh s ≠ 0 := ne_of_gt hch_pos
  have hα_pos_ev : ∀ m : ℕ, s / ((m + 1 : ℕ) : ℝ) < Real.pi / 4 → 0 < α m s := fun m hxlt => by
    set L : ℝ := ((m + 1 : ℕ) : ℝ)
    set x := s / L
    have hx_pos : 0 < x := by positivity
    have hap : 0 < Real.cos x + Real.sin x := by
      have hcp : 0 < Real.cos (Real.pi / 4 - x) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hxlt, Real.pi_pos], by linarith [hx_pos, Real.pi_pos]⟩
      rwa [(e25_sin_cos_pi_div_four_sub x).1, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))] at hcp
    have hbp : 0 < Real.cos x - Real.sin x := by
      have hsp : 0 < Real.sin (Real.pi / 4 - x) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hxlt]) (by linarith [hx_pos, Real.pi_pos])
      rwa [(e25_sin_cos_pi_div_four_sub x).2.1, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))] at hsp
    have hgt1 : 1 < (Real.cos x + Real.sin x) / (Real.cos x - Real.sin x) := by
      rw [one_lt_div hbp]; linarith [Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [hxlt, Real.pi_pos])]
    exact mul_pos (by positivity) (Real.log_pos hgt1)
  have hq_eq_tanh : ∀ (m : ℕ) (t : ℝ), 0 < t → t / ((m + 1 : ℕ) : ℝ) < Real.pi / 4 →
      let x := t / ((m + 1 : ℕ) : ℝ); let n := m + 1
      ((Real.cos x + Real.sin x) ^ n - (Real.cos x - Real.sin x) ^ n) /
      ((Real.cos x + Real.sin x) ^ n + (Real.cos x - Real.sin x) ^ n) =
      Real.sinh (α m t) / Real.cosh (α m t) := by
    intro m t ht hxlt x n
    have hx_pos : 0 < x := by positivity
    have hap : 0 < Real.cos x + Real.sin x := by
      have hcp : 0 < Real.cos (Real.pi / 4 - x) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hxlt, Real.pi_pos], by linarith [hx_pos, Real.pi_pos]⟩
      rwa [(e25_sin_cos_pi_div_four_sub x).1, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))] at hcp
    have hbp : 0 < Real.cos x - Real.sin x := by
      have hsp : 0 < Real.sin (Real.pi / 4 - x) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hxlt]) (by linarith [hx_pos, Real.pi_pos])
      rwa [(e25_sin_cos_pi_div_four_sub x).2.1, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))] at hsp
    have hexp : Real.exp (2 * α m t) = ((Real.cos x + Real.sin x) / (Real.cos x - Real.sin x)) ^ n := by
      have h2α : 2 * α m t = (n : ℝ) * Real.log ((Real.cos x + Real.sin x) / (Real.cos x - Real.sin x)) := by
        dsimp only [α, x, n]; ring
      rw [h2α, Real.exp_nat_mul, Real.exp_log (div_pos hap hbp)]
    rw [Real.sinh_eq, Real.cosh_eq]
    have htr : (Real.exp (α m t) - Real.exp (-α m t)) / 2 / ((Real.exp (α m t) + Real.exp (-α m t)) / 2) =
        (Real.exp (2 * α m t) - 1) / (Real.exp (2 * α m t) + 1) := by
      have he : Real.exp (2 * α m t) = Real.exp (α m t) * Real.exp (α m t) := by rw [← Real.exp_add]; congr 1; ring
      rw [Real.exp_neg, he]; field_simp [ne_of_gt (Real.exp_pos (α m t))]
    rw [htr, hexp, div_pow]; field_simp [ne_of_gt (pow_pos hbp n)]
  -- Chain-rule helper: `linkCurv f (π/4 - s/L) / L² = (H' s ^ 2 - 2 * H s * H'') / (4 * H s ^ 2)`
  have hchain_curv : ∀ (f H H' : ℝ → ℝ) (m : ℕ) (H'' : ℝ),
      0 < H s →
      (∀ᶠ t in nhds s, HasDerivAt H (H' t) t ∧ 0 < H t) →
      HasDerivAt H' H'' s →
      (∀ᶠ t in nhds s, f (Real.pi / 4 - t / ((m + 1 : ℕ) : ℝ)) =
        (2 / ((m + 1 : ℕ) : ℝ)) * Real.sqrt (H t)) →
      linkCurv f (Real.pi / 4 - s / ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ 2 =
        (H' s ^ 2 - 2 * H s * H'') / (4 * H s ^ 2) := by
    intro f H H' m H'' hHs hd1 hd2 hev_t
    set L : ℝ := ((m + 1 : ℕ) : ℝ)
    have hL_ne : L ≠ 0 := ne_of_gt (hL_pos m)
    set φ₀ := Real.pi / 4 - s / L
    set g : ℝ → ℝ := fun t => Real.sqrt (H t)
    set g' : ℝ → ℝ := fun t => H' t / (2 * Real.sqrt (H t))
    set ψ : ℝ → ℝ := fun φ => L * (Real.pi / 4 - φ)
    have hψ_at : ψ φ₀ = s := by dsimp only [ψ, φ₀]; field_simp [hL_ne]; ring
    have hψ_cont : Continuous ψ := continuous_const.mul (continuous_const.sub continuous_id)
    have hψ_d : ∀ φ : ℝ, HasDerivAt ψ (-L) φ := fun φ =>
      (((hasDerivAt_id φ).const_sub (Real.pi / 4)).const_mul L).congr_deriv (by ring)
    have hev_φ : f =ᶠ[nhds φ₀] fun φ => (2 / L) * g (ψ φ) := by
      have hpre := hψ_cont.continuousAt.preimage_mem_nhds (by rwa [hψ_at] : _ ∈ nhds (ψ φ₀))
      filter_upwards [hpre] with φ hφ
      have heq_arg : Real.pi / 4 - ψ φ / L = φ := by dsimp only [ψ]; field_simp [hL_ne]; ring
      simpa only [Set.mem_preimage, Set.mem_setOf_eq, heq_arg] using hφ
    have hg_d_ev : ∀ᶠ t in nhds s, HasDerivAt g (g' t) t :=
      hd1.mono fun t ht => (ht.1.sqrt (ne_of_gt ht.2)).congr_deriv (by dsimp only [g'])
    have hd1_f_ev : deriv f =ᶠ[nhds φ₀] fun φ => -2 * g' (ψ φ) := by
      have hpre_gd := hψ_cont.continuousAt.preimage_mem_nhds (by rwa [hψ_at] : _ ∈ nhds (ψ φ₀))
      filter_upwards [hev_φ.deriv, hpre_gd] with φ hfeq hgd
      rw [hfeq]
      have hcomp := (HasDerivAt.comp (h₂ := g) φ hgd (hψ_d φ)).const_mul (2 / L)
      exact hcomp.deriv.trans (by field_simp [hL_ne])
    have hg'_d : HasDerivAt g' ((2 * Real.sqrt (H s) * H'' - H' s * (H' s / Real.sqrt (H s))) / (4 * H s)) s := by
      have hden_d : HasDerivAt (fun t => 2 * Real.sqrt (H t)) (H' s / Real.sqrt (H s)) s :=
        ((hd1.self_of_nhds.1.sqrt (ne_of_gt hHs)).const_mul 2).congr_deriv (by ring)
      have hden_ne : 2 * Real.sqrt (H s) ≠ 0 := by positivity
      exact (hd2.div hden_d hden_ne).congr_deriv (by
        have hsq : Real.sqrt (H s) ^ 2 = H s := Real.sq_sqrt (le_of_lt hHs)
        rw [show (2 * Real.sqrt (H s)) ^ 2 = 4 * H s by nlinarith [hsq]]; ring)
    have hd2_f : deriv (deriv f) φ₀ =
        2 * L * ((2 * Real.sqrt (H s) * H'' - H' s * (H' s / Real.sqrt (H s))) / (4 * H s)) := by
      rw [hd1_f_ev.deriv_eq]
      have hcomp := (HasDerivAt.comp (h₂ := g') φ₀ (by rwa [hψ_at]) (hψ_d φ₀)).const_mul (-2)
      exact hcomp.deriv.trans (by ring)
    have hf_at : f φ₀ = (2 / L) * Real.sqrt (H s) := by
      have hself : f φ₀ = (2 / L) * g (ψ φ₀) := hev_φ.self_of_nhds
      rwa [hψ_at] at hself
    unfold linkCurv; rw [hd2_f, hf_at]
    have hsq_ne : Real.sqrt (H s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hHs)
    have hsq : Real.sqrt (H s) ^ 2 = H s := Real.sq_sqrt (le_of_lt hHs)
    field_simp [hL_ne, hsq_ne, ne_of_gt hHs]
    nlinarith [hsq]
  -- Shared derivative/limit formulas for `v_m = sinh(α)/cosh(α)` and `w_m = cosh(α)/sinh(α)`
  have hlarge : Set.Ioi (Nat.ceil (4 * s / Real.pi)) ∈ Filter.atTop :=
    Filter.eventually_gt_atTop _
  have hxl_of : ∀ m : ℕ, Nat.ceil (4 * s / Real.pi) < m → s / ((m + 1 : ℕ) : ℝ) < Real.pi / 4 := by
    intro m hm
    have h1 : 4 * s / Real.pi < ((m + 1 : ℕ) : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (Nat.lt_succ_of_lt hm))
    have h2 : 4 * s < ((m + 1 : ℕ) : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp h1
    rw [div_lt_div_iff₀ (hL_pos m) (by norm_num)]; linarith
  have hth_d_comp : ∀ (m : ℕ) (t : ℝ), 0 < t → t / ((m + 1 : ℕ) : ℝ) < Real.pi / 4 →
      HasDerivAt (fun y => Real.sinh (α m y) / Real.cosh (α m y)) (α' m t / Real.cosh (α m t) ^ 2) t :=
    fun m t ht hxlt => by
      have hs1 := (e25_hasDerivAt_sinh (α m t)).comp t (hα_d m t ht hxlt)
      have hc1 := (e25_hasDerivAt_cosh (α m t)).comp t (hα_d m t ht hxlt)
      exact (hs1.div hc1 (ne_of_gt (Real.cosh_pos _))).congr_deriv (by
        have hcs : Real.cosh (α m t) ^ 2 - Real.sinh (α m t) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
        dsimp only [Function.comp_apply, α']; congr 1; linear_combination (Real.cos (2 * (t / ((m + 1 : ℕ) : ℝ))))⁻¹ * hcs)
  have hcth_d_comp : ∀ (m : ℕ) (t : ℝ), 0 < t → t / ((m + 1 : ℕ) : ℝ) < Real.pi / 4 →
      HasDerivAt (fun y => Real.cosh (α m y) / Real.sinh (α m y)) (-(α' m t / Real.sinh (α m t) ^ 2)) t :=
    fun m t ht hxlt => by
      have hα_pos : 0 < α m t := by
        set x := t / ((m + 1 : ℕ) : ℝ)
        have hxp : 0 < x := by positivity
        have hap : 0 < Real.cos x + Real.sin x := by
          have hcp : 0 < Real.cos (Real.pi / 4 - x) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hxlt, Real.pi_pos], by linarith [hxp, Real.pi_pos]⟩
          rwa [(e25_sin_cos_pi_div_four_sub x).1, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))] at hcp
        have hbp : 0 < Real.cos x - Real.sin x := by
          have hsp : 0 < Real.sin (Real.pi / 4 - x) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hxlt]) (by linarith [hxp, Real.pi_pos])
          rwa [(e25_sin_cos_pi_div_four_sub x).2.1, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))] at hsp
        exact mul_pos (by positivity) (Real.log_pos ((one_lt_div hbp).mpr (by linarith [Real.sin_pos_of_pos_of_lt_pi hxp (by linarith [hxlt, Real.pi_pos])])))
      have hsh_ne' : Real.sinh (α m t) ≠ 0 := ne_of_gt (lt_trans hα_pos (e25_sinh_gt_self hα_pos))
      have hs1 := (e25_hasDerivAt_sinh (α m t)).comp t (hα_d m t ht hxlt)
      have hc1 := (e25_hasDerivAt_cosh (α m t)).comp t (hα_d m t ht hxlt)
      exact (hc1.div hs1 hsh_ne').congr_deriv (by
        have hcs : Real.cosh (α m t) ^ 2 - Real.sinh (α m t) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
        dsimp only [Function.comp_apply, α']; rw [← neg_div]; congr 1; linear_combination -((Real.cos (2 * (t / ((m + 1 : ℕ) : ℝ))))⁻¹) * hcs)
  constructor
  · -- Positive soliton curvature convergence
    let v : ℕ → ℝ → ℝ := fun m t => Real.sinh (α m t) / Real.cosh (α m t)
    let v' : ℕ → ℝ → ℝ := fun m t => α' m t / Real.cosh (α m t) ^ 2
    let v'' : ℕ → ℝ → ℝ := fun m t =>
      α'' m t / Real.cosh (α m t) ^ 2 - 2 * α' m t ^ 2 * Real.sinh (α m t) / Real.cosh (α m t) ^ 3
    let Hp : ℕ → ℝ → ℝ := fun m t => u m t * v m t
    let Hp' : ℕ → ℝ → ℝ := fun m t => u' m t * v m t + u m t * v' m t
    let Hp'' : ℕ → ℝ → ℝ := fun m t => u'' m t * v m t + 2 * u' m t * v' m t + u m t * v'' m t
    have hHp_lim : Filter.Tendsto (fun m => Hp m s) Filter.atTop (nhds (s * Real.tanh s)) := by
      simpa [Hp, v, Real.tanh_eq_sinh_div_cosh] using hu_lim.mul (hsh_lim.div hch_lim hch_ne)
    have hHp'_lim : Filter.Tendsto (fun m => Hp' m s) Filter.atTop (nhds (Real.tanh s + s / Real.cosh s ^ 2)) := by
      simpa [Hp', v, v', Real.tanh_eq_sinh_div_cosh] using
        (hu'_lim.mul (hsh_lim.div hch_lim hch_ne)).add (hu_lim.mul (hα'_lim.div (hch_lim.pow 2) (pow_ne_zero 2 hch_ne)))
    have hHp''_lim : Filter.Tendsto (fun m => Hp'' m s) Filter.atTop
        (nhds (2 / Real.cosh s ^ 2 - 2 * s * Real.sinh s / Real.cosh s ^ 3)) := by
      have hv''_lim : Filter.Tendsto (fun m => v'' m s) Filter.atTop (nhds (-2 * Real.sinh s / Real.cosh s ^ 3)) := by
        have ht := (hα''_lim.div (hch_lim.pow 2) (pow_ne_zero 2 hch_ne)).sub
          ((((hα'_lim.pow 2).const_mul 2).mul hsh_lim).div (hch_lim.pow 3) (pow_ne_zero 3 hch_ne))
        convert ht using 1; field_simp [hch_ne]; ring
      have ht := ((hu''_lim.mul (hsh_lim.div hch_lim hch_ne)).add
        ((hu'_lim.const_mul 2).mul (hα'_lim.div (hch_lim.pow 2) (pow_ne_zero 2 hch_ne)))).add
        (hu_lim.mul hv''_lim)
      convert ht using 1; field_simp [hch_ne]; ring
    have hdiv := ((hHp'_lim.pow 2).sub ((hHp_lim.const_mul 2).mul hHp''_lim)).div
      ((hHp_lim.pow 2).const_mul 4) (by
        have : 0 < s * Real.tanh s := by rw [Real.tanh_eq_sinh_div_cosh]; positivity
        positivity)
    rw [e25_soliton_plus_alg hs] at hdiv
    refine hdiv.congr' (Filter.Eventually.mono hlarge fun m hm => ?_)
    have hxlt := hxl_of m hm
    set L : ℝ := ((m + 1 : ℕ) : ℝ)
    have hopen : Set.Ioo (0 : ℝ) (L * Real.pi / 4) ∈ nhds s :=
      isOpen_Ioo.mem_nhds ⟨hs, by
        have h := (div_lt_iff₀ (hL_pos m)).mp hxlt; linarith⟩
    have hv_d : ∀ t ∈ Set.Ioo (0 : ℝ) (L * Real.pi / 4), HasDerivAt (v m) (v' m t) t := fun t ht =>
      hth_d_comp m t ht.1 ((div_lt_iff₀ (hL_pos m)).mpr (by linarith [ht.2]))
    have hv'_d : HasDerivAt (v' m) (v'' m s) s := by
      have hden : HasDerivAt (fun y => Real.cosh (α m y) ^ 2)
          (2 * Real.cosh (α m s) * (Real.sinh (α m s) * α' m s)) s := by
        simpa [mul_comm, mul_assoc] using ((e25_hasDerivAt_cosh (α m s)).comp s (hα_d m s hs hxlt)).pow 2
      exact ((hα'_d m s hs hxlt).div hden (pow_ne_zero 2 (ne_of_gt (Real.cosh_pos _)))).congr_deriv
        (by dsimp only [v'']; field_simp [ne_of_gt (Real.cosh_pos _)])
    have hd1 : ∀ᶠ t in nhds s, HasDerivAt (Hp m) (Hp' m t) t ∧ 0 < Hp m t := by
      filter_upwards [hopen] with t ht
      have hLp : 0 < L := hL_pos m
      have htL_p : 0 < t / L := div_pos ht.1 hLp
      have htl : t / L < Real.pi / 4 := (div_lt_iff₀ hLp).mpr (by linarith [ht.2])
      have hu_p : 0 < u m t := mul_pos (div_pos hLp (by norm_num))
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [htL_p]) (by linarith [htl]))
      have hα_p : 0 < α m t := by
        set x := t / L; have hxp : 0 < x := htL_p
        have hap : 0 < Real.cos x + Real.sin x := by
          have hcp : 0 < Real.cos (Real.pi / 4 - x) := Real.cos_pos_of_mem_Ioo ⟨by linarith [htl, Real.pi_pos], by linarith [hxp, Real.pi_pos]⟩
          rwa [(e25_sin_cos_pi_div_four_sub x).1, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))] at hcp
        have hbp : 0 < Real.cos x - Real.sin x := by
          have hsp : 0 < Real.sin (Real.pi / 4 - x) := Real.sin_pos_of_pos_of_lt_pi (by linarith [htl]) (by linarith [hxp, Real.pi_pos])
          rwa [(e25_sin_cos_pi_div_four_sub x).2.1, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))] at hsp
        exact mul_pos (div_pos hLp (by norm_num)) (Real.log_pos ((one_lt_div hbp).mpr (by linarith [Real.sin_pos_of_pos_of_lt_pi hxp (by linarith [htl, Real.pi_pos])])))
      have hv_p : 0 < v m t := div_pos (lt_trans hα_p (e25_sinh_gt_self hα_p)) (Real.cosh_pos _)
      exact ⟨(hu_d m t).mul (hv_d t ht), mul_pos hu_p hv_p⟩
    have hd2 : HasDerivAt (Hp' m) (Hp'' m s) s :=
      (((hu'_d m s).mul (hv_d s ⟨hs, by have := (div_lt_iff₀ (hL_pos m)).mp hxlt; linarith⟩)).add
        ((hu_d m s).mul hv'_d)).congr_deriv (by dsimp only [Hp'']; ring)
    have hev_eq : ∀ᶠ t in nhds s, coneWarp m (Real.pi / 4 - t / L) = (2 / L) * Real.sqrt (Hp m t) := by
      filter_upwards [hopen] with t ht
      have hLp : 0 < L := hL_pos m
      have htL_p : 0 < t / L := div_pos ht.1 hLp
      have htl : t / L < Real.pi / 4 := (div_lt_iff₀ hLp).mpr (by linarith [ht.2])
      have hsq : coneWarpSq m (Real.pi / 4 - t / L) = (2 / L) ^ 2 * Hp m t := by
        rw [coneWarpSq_eq_cos_two_mul m (by linarith [htl]) (by linarith [htL_p])]
        rcases e25_sin_cos_pi_div_four_sub (t / L) with ⟨hc, hs', hc2⟩
        have hqt := hq_eq_tanh m t ht.1 htl; dsimp only at hqt
        have hsp : Real.sqrt 2 ^ (m + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
        have hsqrt_p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hap : 0 < Real.cos (t / L) + Real.sin (t / L) := by
          have hpos : 0 < Real.cos (Real.pi / 4 - t / L) := Real.cos_pos_of_mem_Ioo ⟨by linarith [htl, Real.pi_pos], by linarith [htL_p, Real.pi_pos]⟩
          rw [hc] at hpos; exact (div_pos_iff_of_pos_right hsqrt_p).mp hpos
        have hbp : 0 < Real.cos (t / L) - Real.sin (t / L) := by
          have hpos : 0 < Real.sin (Real.pi / 4 - t / L) := Real.sin_pos_of_pos_of_lt_pi (by linarith [htl]) (by linarith [htL_p, Real.pi_pos])
          rw [hs'] at hpos; exact (div_pos_iff_of_pos_right hsqrt_p).mp hpos
        have hadd_ne : (Real.cos (t / L) + Real.sin (t / L)) ^ (m + 1) + (Real.cos (t / L) - Real.sin (t / L)) ^ (m + 1) ≠ 0 := by positivity
        rw [hc, hs', hc2, div_pow, div_pow]
        dsimp only [Hp, u, v]
        rw [show Real.sinh (α m t) / Real.cosh (α m t) =
          ((Real.cos (t / L) + Real.sin (t / L)) ^ (m + 1) - (Real.cos (t / L) - Real.sin (t / L)) ^ (m + 1)) /
          ((Real.cos (t / L) + Real.sin (t / L)) ^ (m + 1) + (Real.cos (t / L) - Real.sin (t / L)) ^ (m + 1)) from hqt.symm]
        field_simp [ne_of_gt hLp, hsp, hadd_ne]; ring
      unfold coneWarp; rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    exact (hchain_curv (coneWarp m) (Hp m) (Hp' m) m (Hp'' m s) hd1.self_of_nhds.2 hd1 hd2 hev_eq).symm
  · -- Indefinite soliton curvature convergence
    let w : ℕ → ℝ → ℝ := fun m t => Real.cosh (α m t) / Real.sinh (α m t)
    let w' : ℕ → ℝ → ℝ := fun m t => -(α' m t / Real.sinh (α m t) ^ 2)
    let w'' : ℕ → ℝ → ℝ := fun m t =>
      -(α'' m t / Real.sinh (α m t) ^ 2) + 2 * α' m t ^ 2 * Real.cosh (α m t) / Real.sinh (α m t) ^ 3
    let Hm : ℕ → ℝ → ℝ := fun m t => u m t * w m t
    let Hm' : ℕ → ℝ → ℝ := fun m t => u' m t * w m t + u m t * w' m t
    let Hm'' : ℕ → ℝ → ℝ := fun m t => u'' m t * w m t + 2 * u' m t * w' m t + u m t * w'' m t
    have hHm_lim : Filter.Tendsto (fun m => Hm m s) Filter.atTop (nhds (s * (Real.cosh s / Real.sinh s))) := by
      simpa [Hm, w] using hu_lim.mul (hch_lim.div hsh_lim hsh_ne)
    have hHm'_lim : Filter.Tendsto (fun m => Hm' m s) Filter.atTop
        (nhds (Real.cosh s / Real.sinh s - s / Real.sinh s ^ 2)) := by
      have ht := (hu'_lim.mul (hch_lim.div hsh_lim hsh_ne)).add
        (hu_lim.mul ((hα'_lim.div (hsh_lim.pow 2) (pow_ne_zero 2 hsh_ne)).neg))
      convert ht using 1; field_simp [hsh_ne]; ring
    have hHm''_lim : Filter.Tendsto (fun m => Hm'' m s) Filter.atTop
        (nhds (-2 / Real.sinh s ^ 2 + 2 * s * Real.cosh s / Real.sinh s ^ 3)) := by
      have hw''_lim : Filter.Tendsto (fun m => w'' m s) Filter.atTop (nhds (2 * Real.cosh s / Real.sinh s ^ 3)) := by
        have ht := (hα''_lim.div (hsh_lim.pow 2) (pow_ne_zero 2 hsh_ne)).neg.add
          ((((hα'_lim.pow 2).const_mul 2).mul hch_lim).div (hsh_lim.pow 3) (pow_ne_zero 3 hsh_ne))
        convert ht using 1; field_simp [hsh_ne]; ring
      have ht := ((hu''_lim.mul (hch_lim.div hsh_lim hsh_ne)).add
        ((hu'_lim.const_mul 2).mul ((hα'_lim.div (hsh_lim.pow 2) (pow_ne_zero 2 hsh_ne)).neg))).add
        (hu_lim.mul hw''_lim)
      convert ht using 1; field_simp [hsh_ne]; ring
    have hdiv := ((hHm'_lim.pow 2).sub ((hHm_lim.const_mul 2).mul hHm''_lim)).div
      ((hHm_lim.pow 2).const_mul 4) (by positivity)
    rw [e25_soliton_minus_alg hs] at hdiv
    refine hdiv.congr' (Filter.Eventually.mono hlarge fun m hm => ?_)
    have hxlt := hxl_of m hm
    set L : ℝ := ((m + 1 : ℕ) : ℝ)
    have hopen : Set.Ioo (0 : ℝ) (L * Real.pi / 4) ∈ nhds s :=
      isOpen_Ioo.mem_nhds ⟨hs, by
        have h := (div_lt_iff₀ (hL_pos m)).mp hxlt; linarith⟩
    have hw_d : ∀ t ∈ Set.Ioo (0 : ℝ) (L * Real.pi / 4), HasDerivAt (w m) (w' m t) t := fun t ht =>
      hcth_d_comp m t ht.1 ((div_lt_iff₀ (hL_pos m)).mpr (by linarith [ht.2]))
    have hα_ps : 0 < α m s := hα_pos_ev m hxlt
    have hsh_ps : 0 < Real.sinh (α m s) := lt_trans hα_ps (e25_sinh_gt_self hα_ps)
    have hw'_d : HasDerivAt (w' m) (w'' m s) s := by
      have hden : HasDerivAt (fun y => Real.sinh (α m y) ^ 2)
          (2 * Real.sinh (α m s) * (Real.cosh (α m s) * α' m s)) s := by
        simpa [mul_comm, mul_assoc] using ((e25_hasDerivAt_sinh (α m s)).comp s (hα_d m s hs hxlt)).pow 2
      exact (((hα'_d m s hs hxlt).div hden (pow_ne_zero 2 (ne_of_gt hsh_ps))).neg).congr_deriv
        (by dsimp only [w'']; field_simp [ne_of_gt hsh_ps]; ring)
    have hd1 : ∀ᶠ t in nhds s, HasDerivAt (Hm m) (Hm' m t) t ∧ 0 < Hm m t := by
      filter_upwards [hopen] with t ht
      have hLp : 0 < L := hL_pos m
      have htL_p : 0 < t / L := div_pos ht.1 hLp
      have htl : t / L < Real.pi / 4 := (div_lt_iff₀ hLp).mpr (by linarith [ht.2])
      have hu_p : 0 < u m t := mul_pos (div_pos hLp (by norm_num))
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [htL_p]) (by linarith [htl]))
      have hα_p : 0 < α m t := by
        set x := t / L; have hxp : 0 < x := htL_p
        have hap : 0 < Real.cos x + Real.sin x := by
          have hcp : 0 < Real.cos (Real.pi / 4 - x) := Real.cos_pos_of_mem_Ioo ⟨by linarith [htl, Real.pi_pos], by linarith [hxp, Real.pi_pos]⟩
          rwa [(e25_sin_cos_pi_div_four_sub x).1, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))] at hcp
        have hbp : 0 < Real.cos x - Real.sin x := by
          have hsp : 0 < Real.sin (Real.pi / 4 - x) := Real.sin_pos_of_pos_of_lt_pi (by linarith [htl]) (by linarith [hxp, Real.pi_pos])
          rwa [(e25_sin_cos_pi_div_four_sub x).2.1, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))] at hsp
        exact mul_pos (div_pos hLp (by norm_num)) (Real.log_pos ((one_lt_div hbp).mpr (by linarith [Real.sin_pos_of_pos_of_lt_pi hxp (by linarith [htl, Real.pi_pos])])))
      have hw_p : 0 < w m t := div_pos (Real.cosh_pos _) (lt_trans hα_p (e25_sinh_gt_self hα_p))
      exact ⟨(hu_d m t).mul (hw_d t ht), mul_pos hu_p hw_p⟩
    have hd2 : HasDerivAt (Hm' m) (Hm'' m s) s :=
      (((hu'_d m s).mul (hw_d s ⟨hs, by have := (div_lt_iff₀ (hL_pos m)).mp hxlt; linarith⟩)).add
        ((hu_d m s).mul hw'_d)).congr_deriv (by dsimp only [Hm'']; ring)
    have hev_eq : ∀ᶠ t in nhds s, indefConeWarp m (Real.pi / 4 - t / L) = (2 / L) * Real.sqrt (Hm m t) := by
      filter_upwards [hopen] with t ht
      have hLp : 0 < L := hL_pos m
      have htL_p : 0 < t / L := div_pos ht.1 hLp
      have htl : t / L < Real.pi / 4 := (div_lt_iff₀ hLp).mpr (by linarith [ht.2])
      have hsq : indefConeWarpSq m (Real.pi / 4 - t / L) = (2 / L) ^ 2 * Hm m t := by
        rw [indefConeWarpSq_eq_cos_two_mul m (by linarith [htl]) (by linarith [htL_p])]
        rcases e25_sin_cos_pi_div_four_sub (t / L) with ⟨hc, hs', hc2⟩
        have hqt := hq_eq_tanh m t ht.1 htl; dsimp only at hqt
        have hsp : Real.sqrt 2 ^ (m + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
        have hsqrt_p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hap : 0 < Real.cos (t / L) + Real.sin (t / L) := by
          have hpos : 0 < Real.cos (Real.pi / 4 - t / L) := Real.cos_pos_of_mem_Ioo ⟨by linarith [htl, Real.pi_pos], by linarith [htL_p, Real.pi_pos]⟩
          rw [hc] at hpos; exact (div_pos_iff_of_pos_right hsqrt_p).mp hpos
        have hbp : 0 < Real.cos (t / L) - Real.sin (t / L) := by
          have hpos : 0 < Real.sin (Real.pi / 4 - t / L) := Real.sin_pos_of_pos_of_lt_pi (by linarith [htl]) (by linarith [htL_p, Real.pi_pos])
          rw [hs'] at hpos; exact (div_pos_iff_of_pos_right hsqrt_p).mp hpos
        have hsin_p : 0 < Real.sin (t / L) := Real.sin_pos_of_pos_of_lt_pi htL_p (by linarith [htl, Real.pi_pos])
        have hsub_ne : (Real.cos (t / L) + Real.sin (t / L)) ^ (m + 1) - (Real.cos (t / L) - Real.sin (t / L)) ^ (m + 1) ≠ 0 :=
          ne_of_gt (sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (le_of_lt hbp) (by omega)))
        have hadd_ne : (Real.cos (t / L) + Real.sin (t / L)) ^ (m + 1) + (Real.cos (t / L) - Real.sin (t / L)) ^ (m + 1) ≠ 0 := by positivity
        rw [hc, hs', hc2, div_pow, div_pow]
        dsimp only [Hm, u, w]
        have hinv_qt : Real.cosh (α m t) / Real.sinh (α m t) =
            ((Real.cos (t / L) + Real.sin (t / L)) ^ (m + 1) + (Real.cos (t / L) - Real.sin (t / L)) ^ (m + 1)) /
            ((Real.cos (t / L) + Real.sin (t / L)) ^ (m + 1) - (Real.cos (t / L) - Real.sin (t / L)) ^ (m + 1)) := by
          have := congrArg Inv.inv hqt
          simpa only [inv_div] using this.symm
        rw [hinv_qt]
        field_simp [ne_of_gt hLp, hsp, hsub_ne, hadd_ne]; ring
      unfold indefConeWarp; rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    exact (hchain_curv (indefConeWarp m) (Hm m) (Hm' m) m (Hm'' m s) hd1.self_of_nhds.2 hd1 hd2 hev_eq).symm

/-! ### 4. Exact Sum-of-Squares Identities, Strict Positivity & Unique Zero `s*` -/

set_option maxHeartbeats 800000 in
/-- **Exact Sum-of-Squares Soliton Identities, Strict Gap & Unique Sign-Flip Threshold `s*`**:
1. `solitonKPlus s = (1/(2s) - 1/sinh(2s))² + 1/cosh²(s) > 0` for ALL `s > 0`;
2. `solitonKMinus s = (1/(2s) + 1/sinh(2s))² - 1/sinh²(s)` for ALL `s > 0`;
3. `solitonKMinus s < solitonKPlus s` strictly for ALL `s > 0`;
4. **`∃! s* > 0, solitonKMinus s* = 0`**, with **`s* ∈ (15/8, 19/10)`** (`κ* = e^{2s*} ∈ (42.5, 44.8)`),
   and global sign trichotomy (`< 0` for `0 < s < s*`, `= 0` at `s*`, `> 0` for `s > s*`). -/
theorem soliton_exact_sos_and_unique_zero :
    (∀ s : ℝ, 0 < s →
      solitonKPlus s = (1 / (2 * s) - 1 / Real.sinh (2 * s)) ^ 2 + 1 / Real.cosh s ^ 2 ∧
      0 < solitonKPlus s ∧
      solitonKMinus s = (1 / (2 * s) + 1 / Real.sinh (2 * s)) ^ 2 - 1 / Real.sinh s ^ 2 ∧
      solitonKMinus s < solitonKPlus s) ∧
    (∃! sstar : ℝ, 0 < sstar ∧ solitonKMinus sstar = 0) ∧
    (∃ sstar ∈ Set.Ioo (15 / 8 : ℝ) (19 / 10 : ℝ),
      solitonKMinus sstar = 0 ∧
      (∀ s : ℝ, 0 < s → s < sstar → solitonKMinus s < 0) ∧
      (∀ s : ℝ, sstar < s → 0 < solitonKMinus s)) := by
  have hpart1 : ∀ s : ℝ, 0 < s →
      solitonKPlus s = (1 / (2 * s) - 1 / Real.sinh (2 * s)) ^ 2 + 1 / Real.cosh s ^ 2 ∧
      0 < solitonKPlus s ∧
      solitonKMinus s = (1 / (2 * s) + 1 / Real.sinh (2 * s)) ^ 2 - 1 / Real.sinh s ^ 2 ∧
      solitonKMinus s < solitonKPlus s := by
    intro s hs
    have hsh1 : 0 < Real.sinh s := lt_trans hs (e25_sinh_gt_self hs)
    have hch1 : 0 < Real.cosh s := Real.cosh_pos s
    have hsh2 : Real.sinh (2 * s) = 2 * Real.sinh s * Real.cosh s := Real.sinh_two_mul s
    have hch2 : Real.cosh (2 * s) = Real.cosh s ^ 2 + Real.sinh s ^ 2 := by
      rw [Real.cosh_eq, Real.sinh_eq, Real.cosh_eq, show (2 : ℝ) * s = s + s by ring,
        show -(s + s) = (-s) + (-s) by ring, Real.exp_add, Real.exp_add]; ring
    have hcs : Real.cosh s ^ 2 - Real.sinh s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq s
    have hcs' : Real.cosh s ^ 2 = Real.sinh s ^ 2 + 1 := by linarith [hcs]
    have hE_ne : Real.exp s ≠ 0 := Real.exp_ne_zero s
    have hE2p : Real.exp s ^ 2 + 1 ≠ 0 := by positivity
    have hE_gt1 : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
    have hE2m : Real.exp s ^ 2 - 1 ≠ 0 := ne_of_gt (by nlinarith)
    have hE4m : Real.exp s ^ 4 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (one_lt_pow₀ hE_gt1 (by norm_num)))
    have hE2 : Real.exp (2 * s) = Real.exp s ^ 2 := by rw [show (2 : ℝ) * s = s + s by ring, Real.exp_add]; ring
    have hKp : solitonKPlus s = (1 / (2 * s) - 1 / Real.sinh (2 * s)) ^ 2 + 1 / Real.cosh s ^ 2 := by
      dsimp only [solitonKPlus]; simp only [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hE2]
      field_simp [ne_of_gt hs, hE_ne, hE2p, hE2m, hE4m]; ring
    have hKp_pos : 0 < solitonKPlus s := by rw [hKp]; positivity
    have hKm : solitonKMinus s = (1 / (2 * s) + 1 / Real.sinh (2 * s)) ^ 2 - 1 / Real.sinh s ^ 2 := by
      dsimp only [solitonKMinus]; simp only [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hE2]
      field_simp [ne_of_gt hs, hE_ne, hE2p, hE2m, hE4m]; ring
    have hgap : solitonKMinus s < solitonKPlus s := by
      have hdiff : solitonKPlus s - solitonKMinus s =
          2 * (2 * s * Real.cosh (2 * s) - Real.sinh (2 * s)) / (s * Real.sinh (2 * s) ^ 2) := by
        dsimp only [solitonKPlus, solitonKMinus]
        rw [hsh2, hch2]; field_simp [ne_of_gt hs, ne_of_gt hsh1, ne_of_gt hch1]; ring
      have hnum_pos : 0 < 2 * s * Real.cosh (2 * s) - Real.sinh (2 * s) := by
        have hd : ∀ t : ℝ, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (t * Real.sinh t) t :=
          fun t => (((hasDerivAt_id t).mul (e25_hasDerivAt_cosh t)).sub (e25_hasDerivAt_sinh t)).congr_deriv
            (by dsimp only [id]; ring)
        rcases exists_deriv_eq_slope (fun x => x * Real.cosh x - Real.sinh x) (by linarith : (0 : ℝ) < 2 * s)
          (fun t _ => (hd t).continuousAt.continuousWithinAt)
          (fun t _ => (hd t).differentiableAt.differentiableWithinAt) with ⟨c, hc, hcs_mvt⟩
        rw [(hd c).deriv, zero_mul, Real.sinh_zero, sub_zero, sub_zero, sub_zero] at hcs_mvt
        have hcp : 0 < c * Real.sinh c := mul_pos hc.1 (lt_trans hc.1 (e25_sinh_gt_self hc.1))
        linarith [(div_pos_iff_of_pos_right (by linarith : (0 : ℝ) < 2 * s)).mp (by linarith : 0 < (2 * s * Real.cosh (2 * s) - Real.sinh (2 * s)) / (2 * s))]
      have hden_pos : 0 < s * Real.sinh (2 * s) ^ 2 := mul_pos hs (sq_pos_of_pos (by rw [hsh2]; positivity))
      have hpos : 0 < 2 * (2 * s * Real.cosh (2 * s) - Real.sinh (2 * s)) / (s * Real.sinh (2 * s) ^ 2) :=
        div_pos (by linarith) hden_pos
      linarith
    exact ⟨hKp, hKp_pos, hKm, hgap⟩
  -- Sign equivalence: `sign(solitonKMinus s) = sign(F s)` where `F s = sinh s / (2s) + 1 / (2 cosh s) - 1`
  set F : ℝ → ℝ := fun s => Real.sinh s / (2 * s) + 1 / (2 * Real.cosh s) - 1
  have hKm_factor : ∀ s : ℝ, 0 < s →
      solitonKMinus s = F s * ((1 / (2 * s) + 1 / Real.sinh (2 * s)) + 1 / Real.sinh s) /
        (Real.sinh s) := by
    -- Actually check exact algebraic factor: `1/(2s) + 1/sinh(2s) - 1/sinh(s) = (sinh s / (2s) + 1/(2 cosh s) - 1) / sinh s`!
    intro s hs
    have hsh1 : Real.sinh s ≠ 0 := ne_of_gt (lt_trans hs (e25_sinh_gt_self hs))
    have hch1 : Real.cosh s ≠ 0 := ne_of_gt (Real.cosh_pos s)
    rw [(hpart1 s hs).2.2.1, Real.sinh_two_mul s]
    dsimp only [F]; field_simp [ne_of_gt hs, hsh1, hch1]; ring
  have hfac_pos : ∀ s : ℝ, 0 < s →
      0 < ((1 / (2 * s) + 1 / Real.sinh (2 * s)) + 1 / Real.sinh s) / Real.sinh s := fun s hs => by
    have hsh1 : 0 < Real.sinh s := lt_trans hs (e25_sinh_gt_self hs)
    have hsh2 : 0 < Real.sinh (2 * s) := lt_trans (by linarith) (e25_sinh_gt_self (by linarith))
    positivity
  -- Helper: `F < 0` on `(0, 3/2]` via 4-step MVT bootstrap from `cosh(3/2) < 3`
  have hF_neg_left : ∀ s ∈ Set.Ioc (0 : ℝ) (3 / 2 : ℝ), F s < 0 := by
    have he32_lt : Real.exp (3 / 2 : ℝ) < 5 := by
      have hpow : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      have he1 : Real.exp 1 < (2.71829 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h1 : Real.exp 1 ^ 3 < (2.71829 : ℝ) ^ 3 := pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos _)) (by norm_num)
      have h2 : (2.71829 : ℝ) ^ 3 < (5 : ℝ) ^ 2 := by norm_num
      by_contra h; push_neg at h
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) h 2]
    have hch_le3 : ∀ x ∈ Set.Icc (0 : ℝ) (3 / 2 : ℝ), Real.cosh x ≤ 3 := fun x hx => by
      rw [Real.cosh_eq]
      have h1 : Real.exp x ≤ Real.exp (3 / 2 : ℝ) := Real.exp_le_exp.mpr hx.2
      have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
      linarith
    have hsh_b1 : ∀ x ∈ Set.Icc (0 : ℝ) (3 / 2 : ℝ), Real.sinh x ≤ 3 * x := fun x hx => by
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        rcases exists_deriv_eq_slope Real.sinh hxp
          (fun t _ => (e25_hasDerivAt_sinh t).continuousAt.continuousWithinAt)
          (fun t _ => (e25_hasDerivAt_sinh t).differentiableAt.differentiableWithinAt) with ⟨c, hc, hcs⟩
        rw [(e25_hasDerivAt_sinh c).deriv, Real.sinh_zero, sub_zero, sub_zero] at hcs
        have hc3 : Real.cosh c ≤ 3 := hch_le3 c ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) hx.2⟩
        linarith [(div_le_iff₀ hxp).mp (by linarith : Real.sinh x / x ≤ 3)]
    have hch_b2 : ∀ x ∈ Set.Icc (0 : ℝ) (3 / 2 : ℝ), Real.cosh x ≤ 1 + 3 / 2 * x ^ 2 := fun x hx => by
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        have hd : ∀ t : ℝ, HasDerivAt (fun y => Real.cosh y - 1 - 3 / 2 * y ^ 2) (Real.sinh t - 3 * t) t :=
          fun t => (((e25_hasDerivAt_cosh t).sub_const 1).sub ((hasDerivAt_pow 2 t).const_mul (3 / 2))).congr_deriv (by ring)
        rcases exists_deriv_eq_slope (fun y => Real.cosh y - 1 - 3 / 2 * y ^ 2) hxp
          (fun t _ => (hd t).continuousAt.continuousWithinAt)
          (fun t _ => (hd t).differentiableAt.differentiableWithinAt) with ⟨c, hc, hcs⟩
        rw [(hd c).deriv] at hcs; simp only [Real.cosh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at hcs
        have hle : Real.sinh c - 3 * c ≤ 0 := by linarith [hsh_b1 c ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) hx.2⟩]
        linarith [(div_nonpos_iff.mp (by linarith : (Real.cosh x - 1 - 3 / 2 * x ^ 2) / x ≤ 0)).resolve_left (by intro h; linarith)]
    have hsh_b3 : ∀ x ∈ Set.Icc (0 : ℝ) (3 / 2 : ℝ), Real.sinh x ≤ x + x ^ 3 / 2 := fun x hx => by
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        have hd : ∀ t : ℝ, HasDerivAt (fun y => Real.sinh y - y - y ^ 3 / 2) (Real.cosh t - 1 - 3 / 2 * t ^ 2) t :=
          fun t => (((e25_hasDerivAt_sinh t).sub (hasDerivAt_id t)).sub ((hasDerivAt_pow 3 t).div_const 2)).congr_deriv (by ring)
        rcases exists_deriv_eq_slope (fun y => Real.sinh y - y - y ^ 3 / 2) hxp
          (fun t _ => (hd t).continuousAt.continuousWithinAt)
          (fun t _ => (hd t).differentiableAt.differentiableWithinAt) with ⟨c, hc, hcs⟩
        rw [(hd c).deriv] at hcs; simp only [Real.sinh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero] at hcs
        have hle : Real.cosh c - 1 - 3 / 2 * c ^ 2 ≤ 0 := by linarith [hch_b2 c ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) hx.2⟩]
        linarith [(div_nonpos_iff.mp (by linarith : (Real.sinh x - x - x ^ 3 / 2) / x ≤ 0)).resolve_left (by intro h; linarith)]
    have hch_b4 : ∀ x ∈ Set.Icc (0 : ℝ) (3 / 2 : ℝ), Real.cosh x ≤ 1 + x ^ 2 / 2 + x ^ 4 / 8 := fun x hx => by
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        have hd : ∀ t : ℝ, HasDerivAt (fun y => Real.cosh y - 1 - y ^ 2 / 2 - y ^ 4 / 8) (Real.sinh t - t - t ^ 3 / 2) t :=
          fun t => ((((e25_hasDerivAt_cosh t).sub_const 1).sub ((hasDerivAt_pow 2 t).div_const 2)).sub
            ((hasDerivAt_pow 4 t).div_const 8)).congr_deriv (by ring)
        rcases exists_deriv_eq_slope (fun y => Real.cosh y - 1 - y ^ 2 / 2 - y ^ 4 / 8) hxp
          (fun t _ => (hd t).continuousAt.continuousWithinAt)
          (fun t _ => (hd t).differentiableAt.differentiableWithinAt) with ⟨c, hc, hcs⟩
        rw [(hd c).deriv] at hcs; simp only [Real.cosh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero] at hcs
        have hle : Real.sinh c - c - c ^ 3 / 2 ≤ 0 := by linarith [hsh_b3 c ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) hx.2⟩]
        linarith [(div_nonpos_iff.mp (by linarith : (Real.cosh x - 1 - x ^ 2 / 2 - x ^ 4 / 8) / x ≤ 0)).resolve_left (by intro h; linarith)]
    have hsh_b5 : ∀ x ∈ Set.Icc (0 : ℝ) (3 / 2 : ℝ), Real.sinh x ≤ x + x ^ 3 / 6 + x ^ 5 / 40 := fun x hx => by
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        have hd : ∀ t : ℝ, HasDerivAt (fun y => Real.sinh y - y - y ^ 3 / 6 - y ^ 5 / 40)
            (Real.cosh t - 1 - t ^ 2 / 2 - t ^ 4 / 8) t :=
          fun t => ((((e25_hasDerivAt_sinh t).sub (hasDerivAt_id t)).sub ((hasDerivAt_pow 3 t).div_const 6)).sub
            ((hasDerivAt_pow 5 t).div_const 40)).congr_deriv (by ring)
        rcases exists_deriv_eq_slope (fun y => Real.sinh y - y - y ^ 3 / 6 - y ^ 5 / 40) hxp
          (fun t _ => (hd t).continuousAt.continuousWithinAt)
          (fun t _ => (hd t).differentiableAt.differentiableWithinAt) with ⟨c, hc, hcs⟩
        rw [(hd c).deriv] at hcs; simp only [Real.sinh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero] at hcs
        have hle : Real.cosh c - 1 - c ^ 2 / 2 - c ^ 4 / 8 ≤ 0 := by linarith [hch_b4 c ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) hx.2⟩]
        linarith [(div_nonpos_iff.mp (by linarith : (Real.sinh x - x - x ^ 3 / 6 - x ^ 5 / 40) / x ≤ 0)).resolve_left (by intro h; linarith)]
    have hch_lb : ∀ x : ℝ, 0 ≤ x → 1 + x ^ 2 / 2 ≤ Real.cosh x := fun x hx => by
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        have hd : ∀ t : ℝ, HasDerivAt (fun y => Real.cosh y - 1 - y ^ 2 / 2) (Real.sinh t - t) t :=
          fun t => (((e25_hasDerivAt_cosh t).sub_const 1).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
        rcases exists_deriv_eq_slope (fun y => Real.cosh y - 1 - y ^ 2 / 2) hxp
          (fun t _ => (hd t).continuousAt.continuousWithinAt)
          (fun t _ => (hd t).differentiableAt.differentiableWithinAt) with ⟨c, hc, hcs⟩
        rw [(hd c).deriv] at hcs; simp only [Real.cosh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero] at hcs
        have hge : 0 ≤ Real.sinh c - c := le_of_lt (sub_pos.mpr (e25_sinh_gt_self hc.1))
        linarith [(div_nonneg_iff.mp (by linarith : 0 ≤ (Real.cosh x - 1 - x ^ 2 / 2) / x)).resolve_right (by intro h; linarith)]
    intro s hs
    have hsh := hsh_b5 s ⟨le_of_lt hs.1, hs.2⟩
    have hch := hch_lb s (le_of_lt hs.1)
    have hch_pos : 0 < Real.cosh s := Real.cosh_pos s
    have hs2_le : s ^ 2 ≤ 9 / 4 := by nlinarith [hs.1, hs.2]
    have hs4_le : s ^ 4 ≤ 81 / 16 := by nlinarith [sq_nonneg s, hs2_le]
    have hpoly : 0 < 1 / 3 - 13 / 120 * s ^ 2 - s ^ 4 / 80 := by linarith
    have hprod_pos : s < (2 * s - Real.sinh s) * Real.cosh s := by
      have h1 : s - s ^ 3 / 6 - s ^ 5 / 40 ≤ 2 * s - Real.sinh s := by linarith
      have h1_pos : 0 < s - s ^ 3 / 6 - s ^ 5 / 40 := by
        have : s - s ^ 3 / 6 - s ^ 5 / 40 = s * (1 - s ^ 2 / 6 - s ^ 4 / 40) := by ring
        rw [this]; exact mul_pos hs.1 (by linarith)
      have h2 : (s - s ^ 3 / 6 - s ^ 5 / 40) * (1 + s ^ 2 / 2) =
          s + s ^ 3 * (1 / 3 - 13 / 120 * s ^ 2 - s ^ 4 / 80) := by ring
      have h3 : s < (s - s ^ 3 / 6 - s ^ 5 / 40) * (1 + s ^ 2 / 2) := by
        rw [h2]; linarith [mul_pos (pow_pos hs.1 3) hpoly]
      have h4 : (s - s ^ 3 / 6 - s ^ 5 / 40) * (1 + s ^ 2 / 2) ≤ (2 * s - Real.sinh s) * Real.cosh s :=
        mul_le_mul h1 hch (by positivity) (by linarith)
      linarith
    dsimp only [F]
    rw [show Real.sinh s / (2 * s) + 1 / (2 * Real.cosh s) - 1 =
      (s - (2 * s - Real.sinh s) * Real.cosh s) / (2 * s * Real.cosh s) by
      field_simp [ne_of_gt hs.1, ne_of_gt hch_pos]; ring]
    exact div_neg_of_neg_of_pos (by linarith) (mul_pos (mul_pos (by norm_num) hs.1) hch_pos)
  -- `F` is strictly increasing on `[3/2, ∞)`!
  have hF_mono : StrictMonoOn F (Set.Ici (3 / 2 : ℝ)) := by
    have hF_d : ∀ s : ℝ, 0 < s → HasDerivAt F
        (((s * Real.cosh s - Real.sinh s) - s ^ 2 * (Real.sinh s / Real.cosh s ^ 2)) / (2 * s ^ 2)) s :=
      fun s hs => by
        have h1 : HasDerivAt (fun x => Real.sinh x / (2 * x))
            ((s * Real.cosh s - Real.sinh s) / (2 * s ^ 2)) s :=
          ((e25_hasDerivAt_sinh s).div ((hasDerivAt_id s).const_mul 2) (by positivity)).congr_deriv
            (by dsimp only [id]; field_simp [ne_of_gt hs]; first | done | ring)
        have h2 : HasDerivAt (fun x => 1 / (2 * Real.cosh x))
            (-(Real.sinh s / (2 * Real.cosh s ^ 2))) s :=
          ((hasDerivAt_const s (1 : ℝ)).div ((e25_hasDerivAt_cosh s).const_mul 2) (by positivity)).congr_deriv
            (by field_simp [ne_of_gt (Real.cosh_pos s)]; ring)
        exact ((h1.add h2).sub_const 1).congr_deriv
          (by field_simp [ne_of_gt hs, ne_of_gt (Real.cosh_pos s)]; ring)
    have hg_pos : ∀ s : ℝ, (3 / 2 : ℝ) ≤ s → 0 < s * Real.cosh s - Real.sinh s - s ^ 2 / 2 := by
      have hg32 : 0 < (3 / 2 : ℝ) * Real.cosh (3 / 2) - Real.sinh (3 / 2) - (3 / 2 : ℝ) ^ 2 / 2 := by
        have he1 : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have hpow : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 3 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
        have hE_gt : (4.48 : ℝ) < Real.exp (3 / 2 : ℝ) := by
          have h1 : (4.48 : ℝ) ^ 2 < (2.71828 : ℝ) ^ 3 := by norm_num
          have h2 : (2.71828 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
          by_contra h; push_neg at h
          linarith [pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h 2]
        have hE_lt : Real.exp (3 / 2 : ℝ) < (4.49 : ℝ) := by
          have he1u : Real.exp 1 < (2.71829 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have h1 : Real.exp 1 ^ 3 < (2.71829 : ℝ) ^ 3 := pow_lt_pow_left₀ he1u (le_of_lt (Real.exp_pos _)) (by norm_num)
          have h2 : (2.71829 : ℝ) ^ 3 < (4.49 : ℝ) ^ 2 := by norm_num
          by_contra h; push_neg at h
          linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4.49) h 2]
        rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
        set E := Real.exp (3 / 2 : ℝ)
        have hEp : 0 < E := Real.exp_pos _
        have hinv : E⁻¹ < 1 / 4.48 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) hE_gt
        have hinv_lo : 1 / 4.49 < E⁻¹ := by rw [one_div]; exact inv_strictAnti₀ hEp hE_lt
        linarith
      intro s hs
      by_cases heq : s = 3 / 2
      · subst heq; exact hg32
      · have hgt : (3 / 2 : ℝ) < s := lt_of_le_of_ne hs (Ne.symm heq)
        have hd : ∀ t : ℝ, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x - x ^ 2 / 2)
            (t * (Real.sinh t - 1)) t :=
          fun t => ((((hasDerivAt_id t).mul (e25_hasDerivAt_cosh t)).sub (e25_hasDerivAt_sinh t)).sub
            ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by dsimp only [id]; ring)
        rcases exists_deriv_eq_slope (fun x => x * Real.cosh x - Real.sinh x - x ^ 2 / 2) hgt
          (fun t _ => (hd t).continuousAt.continuousWithinAt)
          (fun t _ => (hd t).differentiableAt.differentiableWithinAt) with ⟨c, hc, hcs⟩
        rw [(hd c).deriv] at hcs
        have hc_pos : 0 < c := by linarith [hc.1]
        have hsh_gt1 : 1 < Real.sinh c := by linarith [e25_sinh_gt_self hc_pos, hc.1]
        have hder_pos : 0 < c * (Real.sinh c - 1) := mul_pos hc_pos (by linarith)
        have hdiff_pos : 0 < s - 3 / 2 := by linarith
        linarith [(div_pos_iff_of_pos_right hdiff_pos).mp (by linarith)]
    refine strictMonoOn_of_deriv_pos (convex_Ici (3 / 2))
      (fun s hs => (hF_d s (by linarith [show (3 / 2 : ℝ) ≤ s from hs])).continuousAt.continuousWithinAt)
      (fun s hs => by
        rw [interior_Ici] at hs
        have hsp : 0 < s := by linarith [show (3 / 2 : ℝ) < s from hs]
        rw [(hF_d s hsp).deriv]
        have hratio_le : Real.sinh s / Real.cosh s ^ 2 ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos s)) (by norm_num)]
          nlinarith [Real.cosh_sq_sub_sinh_sq s, sq_nonneg (Real.sinh s - 1)]
        have hnum : 0 < (s * Real.cosh s - Real.sinh s) - s ^ 2 * (Real.sinh s / Real.cosh s ^ 2) := by
          have := mul_le_mul_of_nonneg_left hratio_le (sq_nonneg s)
          linarith [hg_pos s (le_of_lt hs)]
        exact div_pos hnum (by positivity))
  -- Tight numerical bracket `F(15/8) < 0 < F(19/10)` (`κ* = e^{2s*} ∈ (42.5, 44.8)`)
  have hF_lo : F (15 / 8) < 0 := by
    have he1_gt : (2.7182818 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he1_lt : Real.exp 1 < (2.7182819 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp (15 / 8 : ℝ) ^ 8 = Real.exp 1 ^ 15 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have hE_gt : (6.52 : ℝ) < Real.exp (15 / 8 : ℝ) := by
      have h1 : (6.52 : ℝ) ^ 8 < (2.7182818 : ℝ) ^ 15 := by norm_num
      have h2 : (2.7182818 : ℝ) ^ 15 < Real.exp 1 ^ 15 := pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num)
      by_contra h; push_neg at h
      linarith [pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h 8]
    have hE_lt : Real.exp (15 / 8 : ℝ) < (6.522 : ℝ) := by
      have h1 : Real.exp 1 ^ 15 < (2.7182819 : ℝ) ^ 15 := pow_lt_pow_left₀ he1_lt (le_of_lt (Real.exp_pos _)) (by norm_num)
      have h2 : (2.7182819 : ℝ) ^ 15 < (6.522 : ℝ) ^ 8 := by norm_num
      by_contra h; push_neg at h
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6.522) h 8]
    dsimp only [F]; rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    set E := Real.exp (15 / 8 : ℝ)
    have hEp : 0 < E := Real.exp_pos _
    have hinv : 1 / 6.522 < E⁻¹ := by rw [one_div]; exact inv_strictAnti₀ hEp hE_lt
    have hsh_lt : (E - E⁻¹) / 2 < (6.522 - 1 / 6.522) / 2 := by linarith
    have hterm1 : ((E - E⁻¹) / 2) / (2 * (15 / 8 : ℝ)) < (((6522 / 1000 : ℝ) - 1 / (6522 / 1000 : ℝ)) / 2) / (15 / 4) := by
      rw [show (2 * (15 / 8 : ℝ)) = 15 / 4 by norm_num]
      exact div_lt_div_of_pos_right (by norm_num at hsh_lt ⊢; linarith) (by norm_num)
    have hterm2 : 1 / (2 * ((E + E⁻¹) / 2)) < 1 / (2 * (((652 / 100 : ℝ) + 1 / (6522 / 1000 : ℝ)) / 2)) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by norm_num at hE_gt hinv ⊢; linarith)
    have hnum_lo : (((6522 / 1000 : ℝ) - 1 / (6522 / 1000 : ℝ)) / 2) / (15 / 4) +
        1 / (2 * (((652 / 100 : ℝ) + 1 / (6522 / 1000 : ℝ)) / 2)) - 1 < 0 := by norm_num
    linarith
  have hF_hi : 0 < F (19 / 10) := by
    have he1_gt : (2.7182818 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he1_lt : Real.exp 1 < (2.7182819 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp (19 / 10 : ℝ) ^ 10 = Real.exp 1 ^ 19 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have hE_gt : (6.685 : ℝ) < Real.exp (19 / 10 : ℝ) := by
      have h1 : (6.685 : ℝ) ^ 10 < (2.7182818 : ℝ) ^ 19 := by norm_num
      have h2 : (2.7182818 : ℝ) ^ 19 < Real.exp 1 ^ 19 := pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num)
      by_contra h; push_neg at h
      linarith [pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h 10]
    have hE_lt : Real.exp (19 / 10 : ℝ) < (6.687 : ℝ) := by
      have h1 : Real.exp 1 ^ 19 < (2.7182819 : ℝ) ^ 19 := pow_lt_pow_left₀ he1_lt (le_of_lt (Real.exp_pos _)) (by norm_num)
      have h2 : (2.7182819 : ℝ) ^ 19 < (6.687 : ℝ) ^ 10 := by norm_num
      by_contra h; push_neg at h
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6.687) h 10]
    dsimp only [F]; rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    set E := Real.exp (19 / 10 : ℝ)
    have hEp : 0 < E := Real.exp_pos _
    have hinv_hi : E⁻¹ < 1 / 6.685 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) hE_gt
    have hterm1 : (((6685 / 1000 : ℝ) - 1 / (6685 / 1000 : ℝ)) / 2) / (19 / 5) < ((E - E⁻¹) / 2) / (2 * (19 / 10 : ℝ)) := by
      rw [show (2 * (19 / 10 : ℝ)) = 19 / 5 by norm_num]
      exact div_lt_div_of_pos_right (by norm_num at hE_gt hinv_hi ⊢; linarith) (by norm_num)
    have hterm2 : 1 / (2 * (((6687 / 1000 : ℝ) + 1 / (6685 / 1000 : ℝ)) / 2)) < 1 / (2 * ((E + E⁻¹) / 2)) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by norm_num at hE_lt hinv_hi ⊢; linarith)
    have hnum_hi : 0 < (((6685 / 1000 : ℝ) - 1 / (6685 / 1000 : ℝ)) / 2) / (19 / 5) +
        1 / (2 * (((6687 / 1000 : ℝ) + 1 / (6685 / 1000 : ℝ)) / 2)) - 1 := by norm_num
    linarith
  have hcont_F : ContinuousOn F (Set.Icc (15 / 8 : ℝ) (19 / 10 : ℝ)) := fun s hs =>
    (((Real.continuous_sinh.continuousAt.div ((continuous_const (y := (2 : ℝ))).mul continuous_id).continuousAt
        (ne_of_gt (by linarith [hs.1] : (0 : ℝ) < 2 * s))).add
      (continuousAt_const.div ((continuous_const (y := (2 : ℝ))).mul Real.continuous_cosh).continuousAt
        (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.cosh_pos s))))).sub
      continuousAt_const).continuousWithinAt
  rcases intermediate_value_Icc (by norm_num : (15 / 8 : ℝ) ≤ 19 / 10) hcont_F ⟨le_of_lt hF_lo, le_of_lt hF_hi⟩
    with ⟨sstar, hsstar, hFs_eq⟩
  have hsstar_ioo : sstar ∈ Set.Ioo (15 / 8 : ℝ) (19 / 10 : ℝ) :=
    ⟨lt_of_le_of_ne hsstar.1 fun h => by rw [← h] at hFs_eq; linarith,
     lt_of_le_of_ne hsstar.2 fun h => by rw [h] at hFs_eq; linarith⟩
  have hsstar_pos : 0 < sstar := by linarith [hsstar_ioo.1]
  have hKm_zero : solitonKMinus sstar = 0 := by rw [hKm_factor sstar hsstar_pos, hFs_eq, zero_mul, zero_div]
  have hKm_neg : ∀ s : ℝ, 0 < s → s < sstar → solitonKMinus s < 0 := fun s hs0 hlt => by
    have hFs_neg : F s < 0 := by
      by_cases hle : s ≤ 3 / 2
      · exact hF_neg_left s ⟨hs0, hle⟩
      · have := hF_mono (show (3 / 2 : ℝ) ≤ s by linarith) (show (3 / 2 : ℝ) ≤ sstar by linarith [hsstar_ioo.1]) hlt
        linarith
    rw [hKm_factor s hs0, mul_div_assoc]
    exact mul_neg_of_neg_of_pos hFs_neg (hfac_pos s hs0)
  have hKm_pos : ∀ s : ℝ, sstar < s → 0 < solitonKMinus s := fun s hgt => by
    have hs0 : 0 < s := by linarith [hsstar_pos]
    have hFs_pos : 0 < F s := by
      have := hF_mono (show (3 / 2 : ℝ) ≤ sstar by linarith [hsstar_ioo.1]) (show (3 / 2 : ℝ) ≤ s by linarith [hsstar_ioo.1]) hgt
      linarith
    rw [hKm_factor s hs0, mul_div_assoc]
    exact mul_pos hFs_pos (hfac_pos s hs0)
  refine ⟨hpart1, ⟨sstar, ⟨hsstar_pos, hKm_zero⟩, ?_⟩,
    ⟨sstar, hsstar_ioo, hKm_zero, hKm_neg, hKm_pos⟩⟩
  intro y ⟨hy0, hyz⟩
  rcases lt_trichotomy y sstar with hlt | heq | hgt
  · linarith [hKm_neg y hy0 hlt]
  · exact heq
  · linarith [hKm_pos y hgt]

/-! ### 5. Exact `L = 2` `E22`↔`E24` Bridge & Concrete Even-Depth / Soliton Witnesses -/

/-- Exact unification of `E22`'s indefinite rich limit (`P = diag(a, -a)`, `c → 0⁺`) with
`E24`'s `L = 2` indefinite cone (`r = √(2|a|)`), plus concrete even-depth (`L = 2`) balanced
indefinite matrix realization and soliton overshoot witnesses. -/
theorem e25_l2_arcsinh_bridge_and_witnesses (a : ℝ) (ha : a ≠ 0) :
    let r := Real.sqrt (2 * |a|)
    let uPlus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0]
    let uMinus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0]
    let e2 : Fin 3 → ℝ := ![0, 0, 1]
    let K02 := fun c : ℝ =>
      secCurvPlane (fun y => arcsinhG c (WithLp.toLp 2 y))
        (fun y => arcsinhK c (WithLp.toLp 2 y)) uPlus e2 ![a, -a, 0]
    let Rscal := fun c : ℝ =>
      2 * (secCurvPlane (fun y => arcsinhG c (WithLp.toLp 2 y))
              (fun y => arcsinhK c (WithLp.toLp 2 y)) uPlus uMinus ![a, -a, 0] +
           K02 c +
           secCurvPlane (fun y => arcsinhG c (WithLp.toLp 2 y))
              (fun y => arcsinhK c (WithLp.toLp 2 y)) uMinus e2 ![a, -a, 0])
    ((linkCurv (indefConeWarp 1) (Real.pi / 8) - 1) / (2 * r ^ 2) = -(1 / (4 * |a|)) ∧
      Filter.Tendsto K02 (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (4 * |a|)))) ∧
      Filter.Tendsto Rscal (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (2 * |a|))))) ∧
    (deepRealize (indefBalancedChain 1 (Real.sqrt 2) (Real.pi / 4) 0) =
      Matrix.of ![![1, 0], ![0, -1]] ∧
      ∀ j : Fin 1, deepImbalance (indefBalancedChain 1 (Real.sqrt 2) (Real.pi / 4) 0) j = 0) ∧
    solitonKMinus 1 < 0 ∧ 0 < solitonKMinus 2 ∧ solitonKMinus 2 < solitonKMinus 3 := by
  intro r uPlus uMinus e2 K02 Rscal
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hKc : (linkCurv (indefConeWarp 1) (Real.pi / 8) - 1) / (2 * r ^ 2) = -(1 / (4 * |a|)) := by
    rw [(indefCone_curv_l1_and_l2 hr_pos (by positivity) (by linarith [Real.pi_pos])).2.2.2.2.2.1]
    rw [Real.sq_sqrt (by positivity)]; ring
  have hlim_base := (arcsinhG_antiscalar_line_curvature (by norm_num : (0 : ℝ) < 1) a).2.2.2.2.2.2.2.2.2 ha
  have hk02_lim : Filter.Tendsto K02 (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (4 * |a|)))) :=
    hlim_base.1.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun c hc =>
      ((arcsinhG_antiscalar_line_curvature hc a).2.1).symm)
  have hrscal_lim : Filter.Tendsto Rscal (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (2 * |a|)))) :=
    hlim_base.2.2.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun c hc =>
      ((arcsinhG_antiscalar_line_curvature hc a).2.2.2.2.2.1).symm)
  -- Even-depth `L = 2` concrete balanced indefinite realization `P = diag(1, -1)`
  have hprod_sqrt2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hR0 : rot2Mat 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot2Mat]
  have hW0 : indefBalancedChain 1 (Real.sqrt 2) (Real.pi / 4) 0 0 =
      Matrix.of ![![1, 0], ![0, 1]] := by
    simp only [indefBalancedChain, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, hR0,
      Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Real.cos_pi_div_four,
      Real.sin_pi_div_four, hprod_sqrt2]
  have hW0_one : indefBalancedChain 1 (Real.sqrt 2) (Real.pi / 4) 0 0 = 1 := by
    rw [hW0]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hW1 : indefBalancedChain 1 (Real.sqrt 2) (Real.pi / 4) 0 1 =
      Matrix.of ![![1, 0], ![0, -1]] := by
    simp only [indefBalancedChain, Fin.val_one, lt_self_iff_false, ↓reduceIte, hR0,
      Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Real.cos_pi_div_four,
      Real.sin_pi_div_four, hprod_sqrt2]
  have hL2_real : deepRealize (indefBalancedChain 1 (Real.sqrt 2) (Real.pi / 4) 0) =
      Matrix.of ![![1, 0], ![0, -1]] := by
    unfold deepRealize
    rw [suffixProd_step _ 0 (by omega), suffixProd_step _ 1 (by omega), suffixProd_self, Matrix.one_mul]
    have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    have h1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
    rw [h0, h1, hW0_one, Matrix.mul_one, hW1]
  have hL2_bal : ∀ j : Fin 1, deepImbalance (indefBalancedChain 1 (Real.sqrt 2) (Real.pi / 4) 0) j = 0 := by
    intro j; fin_cases j; unfold deepImbalance
    have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    have h1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
    change indefBalancedChain 1 (Real.sqrt 2) (Real.pi / 4) 0 0 *
        (indefBalancedChain 1 (Real.sqrt 2) (Real.pi / 4) 0 0)ᵀ -
      (indefBalancedChain 1 (Real.sqrt 2) (Real.pi / 4) 0 1)ᵀ *
        indefBalancedChain 1 (Real.sqrt 2) (Real.pi / 4) 0 1 = 0
    rw [hW0_one, hW1]
    ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  -- Soliton overshoot witness: `K_sol^-(1) < 0 < K_sol^-(2) < K_sol^-(3)`
  rcases soliton_exact_sos_and_unique_zero.2.2 with ⟨sstar, hsstar, _, hneg, hpos⟩
  have hKm1 : solitonKMinus 1 < 0 := hneg 1 (by norm_num) (by linarith [hsstar.1])
  have hKm2 : 0 < solitonKMinus 2 := hpos 2 (by linarith [hsstar.2])
  have hKm23 : solitonKMinus 2 < solitonKMinus 3 := by
    have he1_lo : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he1_hi : Real.exp 1 < (2.71829 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hK2_lt : solitonKMinus 2 < 0.01 := by
      have hE4_eq : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hE4_lo : (54.59 : ℝ) < Real.exp 4 := by rw [hE4_eq]; have := pow_lt_pow_left₀ he1_lo (by norm_num) (by norm_num : 4 ≠ 0); linarith [show (54.59 : ℝ) < 2.71828 ^ 4 by norm_num]
      have hE4_hi : Real.exp 4 < (54.61 : ℝ) := by rw [hE4_eq]; have := pow_lt_pow_left₀ he1_hi (le_of_lt (Real.exp_pos _)) (by norm_num : 4 ≠ 0); linarith [show (2.71829 : ℝ) ^ 4 < 54.61 by norm_num]
      dsimp only [solitonKMinus]
      rw [show (2 : ℝ) * 2 = 4 by norm_num, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
      have hinv_lo : 1 / 54.61 < (Real.exp 4)⁻¹ := by rw [one_div]; exact inv_strictAnti₀ (Real.exp_pos _) hE4_hi
      have hinv_hi : (Real.exp 4)⁻¹ < 1 / 54.59 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) hE4_lo
      have hsh_lo : (54.59 - 1 / 54.59) / 2 < (Real.exp 4 - (Real.exp 4)⁻¹) / 2 := by linarith
      have hsh_hi : (Real.exp 4 - (Real.exp 4)⁻¹) / 2 < (54.61 - 1 / 54.61) / 2 := by linarith
      have hch_lo : (54.59 + 1 / 54.61) / 2 < (Real.exp 4 + (Real.exp 4)⁻¹) / 2 := by linarith
      have hsh_pos : 0 < (Real.exp 4 - (Real.exp 4)⁻¹) / 2 := by linarith [show (0 : ℝ) < (54.59 - 1 / 54.59) / 2 by norm_num]
      have h2 : (2 * ((54.59 + 1 / 54.61) / 2) + 1) / ((54.61 - 1 / 54.61) / 2) ^ 2 <
          (2 * ((Real.exp 4 + (Real.exp 4)⁻¹) / 2) + 1) / ((Real.exp 4 - (Real.exp 4)⁻¹) / 2) ^ 2 :=
        calc (2 * ((54.59 + 1 / 54.61) / 2) + 1) / ((54.61 - 1 / 54.61) / 2) ^ 2
            ≤ (2 * ((54.59 + 1 / 54.61) / 2) + 1) / ((Real.exp 4 - (Real.exp 4)⁻¹) / 2) ^ 2 :=
              div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hsh_pos)
                (pow_le_pow_left₀ (le_of_lt hsh_pos) (le_of_lt hsh_hi) 2)
          _ < (2 * ((Real.exp 4 + (Real.exp 4)⁻¹) / 2) + 1) / ((Real.exp 4 - (Real.exp 4)⁻¹) / 2) ^ 2 :=
              div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hsh_pos)
      have h3 : 1 / (2 * ((Real.exp 4 - (Real.exp 4)⁻¹) / 2)) < 1 / (2 * ((54.59 - 1 / 54.59) / 2)) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      linarith [show 1 / (4 * (2 : ℝ) ^ 2) - (2 * ((54.59 + 1 / 54.61) / 2) + 1) / ((54.61 - 1 / 54.61) / 2) ^ 2 + 1 / (2 * ((54.59 - 1 / 54.59) / 2)) < 0.01 by norm_num]
    have hK3_gt : (0.01 : ℝ) < solitonKMinus 3 := by
      have hE6_eq : Real.exp (6 : ℝ) = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      have hE6_lo : (403 : ℝ) < Real.exp 6 := by rw [hE6_eq]; have := pow_lt_pow_left₀ he1_lo (by norm_num) (by norm_num : 6 ≠ 0); linarith [show (403 : ℝ) < 2.71828 ^ 6 by norm_num]
      have hE6_hi : Real.exp 6 < (404 : ℝ) := by rw [hE6_eq]; have := pow_lt_pow_left₀ he1_hi (le_of_lt (Real.exp_pos _)) (by norm_num : 6 ≠ 0); linarith [show (2.71829 : ℝ) ^ 6 < 404 by norm_num]
      dsimp only [solitonKMinus]
      rw [show (2 : ℝ) * 3 = 6 by norm_num, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
      have hinv_lo : 1 / 404 < (Real.exp 6)⁻¹ := by rw [one_div]; exact inv_strictAnti₀ (Real.exp_pos _) hE6_hi
      have hinv_hi : (Real.exp 6)⁻¹ < 1 / 403 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) hE6_lo
      have hsh_lo : (403 - 1 / 403) / 2 < (Real.exp 6 - (Real.exp 6)⁻¹) / 2 := by linarith
      have hsh_hi : (Real.exp 6 - (Real.exp 6)⁻¹) / 2 < (404 - 1 / 404) / 2 := by linarith
      have hch_hi : (Real.exp 6 + (Real.exp 6)⁻¹) / 2 < (404 + 1 / 403) / 2 := by linarith
      have hsh_pos : 0 < (Real.exp 6 - (Real.exp 6)⁻¹) / 2 := by linarith [show (0 : ℝ) < (403 - 1 / 403) / 2 by norm_num]
      have h2 : (2 * ((Real.exp 6 + (Real.exp 6)⁻¹) / 2) + 1) / ((Real.exp 6 - (Real.exp 6)⁻¹) / 2) ^ 2 <
          (2 * ((404 + 1 / 403) / 2) + 1) / ((403 - 1 / 403) / 2) ^ 2 :=
        calc (2 * ((Real.exp 6 + (Real.exp 6)⁻¹) / 2) + 1) / ((Real.exp 6 - (Real.exp 6)⁻¹) / 2) ^ 2
            ≤ (2 * ((Real.exp 6 + (Real.exp 6)⁻¹) / 2) + 1) / ((403 - 1 / 403) / 2) ^ 2 :=
              div_le_div_of_nonneg_left (by linarith [Real.exp_pos (6 : ℝ), inv_pos.mpr (Real.exp_pos (6 : ℝ))])
                (by norm_num) (pow_le_pow_left₀ (by norm_num) (le_of_lt hsh_lo) 2)
          _ < (2 * ((404 + 1 / 403) / 2) + 1) / ((403 - 1 / 403) / 2) ^ 2 :=
              div_lt_div_of_pos_right (by linarith) (by norm_num)
      have h3 : 1 / (3 * ((404 - 1 / 404) / 2)) < 1 / (3 * ((Real.exp 6 - (Real.exp 6)⁻¹) / 2)) :=
        div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
      linarith [show (0.01 : ℝ) < 1 / (4 * (3 : ℝ) ^ 2) - (2 * ((404 + 1 / 403) / 2) + 1) / ((403 - 1 / 403) / 2) ^ 2 + 1 / (3 * ((404 - 1 / 404) / 2)) by norm_num]
    linarith
  exact ⟨⟨hKc, hk02_lim, hrscal_lim⟩, ⟨hL2_real, hL2_bal⟩, hKm1, hKm2, hKm23⟩

end TheoryLab.NNSubRiemannian
