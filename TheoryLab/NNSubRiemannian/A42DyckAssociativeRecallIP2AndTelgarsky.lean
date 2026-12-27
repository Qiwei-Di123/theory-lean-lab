import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# A42 (`A-6` | Level-2 Deepening): Dyck-1 / `a^n b^n` vs. Finite-State Automata, Associative Recall & `IP₂` Lindsey Communication Lower Bound, and Telgarsky ReLU Sawtooth Depth–Width Separation

## Mathematical Intent
Deepens the **Level-2 Expressivity, Circuit Complexity & Formal-Language Separations (`A-6`)**
frontier (**200th Lean file in `TheoryLab`!**), proving three foundational, non-asymptotic
architectural separation theorems beyond `A37`:
1. **`causal_attention_dyck1_anbn_vs_fsa`**:
   - Construct an explicit constant-width 2-layer causal uniform-attention network with `<BOS>`
     and constant-width ReLU violation gates (`gateDyck`, `gateOrder`, `gateEnd`).
   - Prove exact recognition (`score = 0 ↔ w ∈ L`) for **arbitrary word length `T = w.length`**:
     - `isDyck1 w` (all prefix balances `≥ 0` and final balance `0`) via `dyckScore w`;
     - `isAnBn w` (`∃ n, w = true^n ++ false^n`) via `anbnScore w`.
   - Prove exact inverse-polynomial rejection margins: Layer-1 per-step violation gates and the
     unnormalized sum readout have exact margin **`≥ 1 / (T + 1)`** (requiring `O(log T)` bits of
     precision), and the Layer-2 causally-averaged readout has exact margin **`≥ 1 / (T + 1)²`**
     (`2 log(T + 1)` bits).
   - Prove by Myhill–Nerode pigeonhole that **no `Q`-state deterministic finite automaton / RNN**
     (for any `Q : ℕ`) can recognize either `isDyck1` or `isAnBn`.
2. **`associative_recall_and_ip2_lindsey_lower_bound`**:
   - **Associative Recall Bottleneck**: Any `M`-state bottleneck `(enc, dec)` compressing `k`
     Boolean key-value pairs achieves exact-recall accuracy `≤ M / 2^k` (requiring `M ≥ 2^k`, i.e.,
     `≥ k` bits for full recall), whereas 1-layer softmax attention with matching logit `β`
     achieves matching weight `e^β / (e^β + k - 1)` (reaching `≥ 1 - δ` at `β ≥ log((k-1)(1-δ)/δ)`,
     and `> 2/3` / positive `±1` margin at `β = log(2k)`).
   - **Walsh–Hadamard `IP₂` & Lindsey's Lemma**: The `2^k × 2^k` inner-product-mod-2 sign matrix
     `H_k` is symmetric, satisfies `H_kᵀ H_k = 2^k I`, has full rank `2^k`, and satisfies Lindsey's
     spectral inequality `(uᵀ H_k v)² ≤ 2^k ‖u‖₂² ‖v‖₂²`.
   - **Randomized 1-Way Communication & Bilinear Norm Lower Bounds**: Any randomized (shared +
     private randomness) 1-way `M`-message protocol achieving expected accuracy `p ≥ 1/2` on `IP₂`
     satisfies **`M ≥ (2p - 1)² · 2^k`** (with explicit deterministic corollary), and any bilinear
     attention approximator `⟪a(x), b(y)⟫` of arbitrary embedding dimension `r` with norms
     `‖a(x)‖₂ ≤ A, ‖b(y)‖₂ ≤ B` satisfies **`A B ≥ (2p - 1) · 2^{k/2}`**.
3. **`telgarsky_relu_sawtooth_depth_width_separation`**:
   - Depth-`L` composition `sawtooth L = tent^[L]` of a 3-ReLU tent layer (`3L` total neurons) maps
     `[0, 1]` into `[0, 1]` and hits exact alternating `{0, 1}` values on all `2^L + 1` dyadic grid
     points `m / 2^L` (`0` for even `m`, `1` for odd `m`).
   - Any 1-hidden-layer width-`K` ReLU network with **`K < 2^{L-1}`** (for `L ≥ 1`) has at least
     one kink-free open pair `(2i/2^L, (2i+2)/2^L)` by pigeonhole, forcing affine midpoint equality
     and hence uniform approximation error **`≥ 1/2`** on the dyadic grid (and on `[0, 1]`).
4. **`expressivity_a42_witness`**:
   - Concrete witnesses for `Dyck-1` / `a^n b^n` (`"(())"`, `"()()"`, `")("`), `k = 4` associative
     recall (`M < 16` vs `β = 4` giving weight `> 9/10`), `k = 3` `IP₂` Hadamard (`H₃ᵀ H₃ = 8I`,
     `rank = 8`, `p = 3/4 ⇒ M ≥ 2`, `A B ≥ √2`), and Telgarsky `L = 4` (`12` vs `K < 8`) and
     `L = 10` (`30` vs `K < 512`).

## Honest Scope Note
- In Theorem 1, we use exact causal uniform attention (zero-logit/infinite-context averaging with
  exact real arithmetic) and ReLU gates with `<BOS>` at position `0`; Layer-1 violations have exact
  margin `1/(T+1)` while Layer-2 uniform-averaged violations have exact margin `1/(T+1)²` (both
  `O(log T)` bits of precision).
- In Theorem 2, randomized 1-way protocols are modeled over finite shared-randomness distributions
  with arbitrary stochastic Alice message distributions and Bob outputs in `[-1, 1]`.
- In Theorem 3, the shallow lower bound targets 1-hidden-layer ReLU networks with `K < 2^{L-1}`
  against the depth-`L` width-`3` sawtooth (rather than general arbitrary-depth `L_s < L` circuits).
-/

noncomputable section

namespace TheoryLab.NNSubRiemannian.A42

open scoped BigOperators

/-- Scalar ReLU activation `max(0, x)`. -/
def relu (x : ℝ) : ℝ := max 0 x

/-! ### Section 1: 2-Layer Causal Uniform Attention on `Dyck-1` & `a^n b^n` vs. Finite-State Automata -/

/-- Signed integer token increment: `true` (`'('` / `'a'`) ↦ `+1`, `false` (`')'` / `'b'`) ↦ `-1`. -/
def tokInt (b : Bool) : ℤ := if b then 1 else -1

/-- Real token increment: `true` ↦ `+1`, `false` ↦ `-1`. -/
def tokVal (b : Bool) : ℝ := if b then 1 else -1

/-- Indicator for closing / `'b'` token (`false` ↦ `1`, `true` ↦ `0`). -/
def tokIsB (b : Bool) : ℝ := if b then 0 else 1

/-- Integer prefix balance of a token list. -/
def listBalInt (w : List Bool) : ℤ := (w.map tokInt).sum

/-- Real prefix balance of a token list. -/
def listBal (w : List Bool) : ℝ := (w.map tokVal).sum

/-- `Dyck-1` balanced parenthesis language on `Bool` (`true` = `'('`, `false` = `')'`). -/
def isDyck1 (w : List Bool) : Prop :=
  (∀ k : ℕ, k ≤ w.length → 0 ≤ listBalInt (w.take k)) ∧ listBalInt w = 0

/-- Context-free counting language `a^n b^n` on `Bool` (`true` = `'a'`, `false` = `'b'`). -/
def isAnBn (w : List Bool) : Prop :=
  ∃ n : ℕ, w = List.replicate n true ++ List.replicate n false

/-- `<BOS>` indicator at sequence position `0`. -/
def embBos (t : ℕ) : ℝ := if t = 0 then 1 else 0

/-- Value embedding with `<BOS>` at position `0` and token `w[j]` at position `j + 1`. -/
def embV (w : List Bool) (t : ℕ) : ℝ :=
  match t with
  | 0 => 0
  | j + 1 =>
    match w[j]? with
    | some b => tokVal b
    | none => 0

/-- `'b'`-token indicator embedding with `<BOS>` at position `0`. -/
def embB (w : List Bool) (t : ℕ) : ℝ :=
  match t with
  | 0 => 0
  | j + 1 =>
    match w[j]? with
    | some b => tokIsB b
    | none => 0

/-- Causal uniform-attention average over positions `0, 1, ..., t`. -/
def causalAvg (t : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range (t + 1), f j) / ((t + 1 : ℕ) : ℝ)

/-- Layer-1 `<BOS>` attention weight at position `t`. -/
def layer1Bos (t : ℕ) : ℝ := causalAvg t embBos

/-- Layer-1 causal uniform balance readout at position `t`. -/
def layer1Bal (w : List Bool) (t : ℕ) : ℝ := causalAvg t (embV w)

/-- Layer-1 causal uniform fraction of `'b'` tokens up to position `t`. -/
def layer1SeenB (w : List Bool) (t : ℕ) : ℝ := causalAvg t (embB w)

/-- Layer-1 ReLU gate detecting a negative prefix balance at position `t`. -/
def gateDyck (w : List Bool) (t : ℕ) : ℝ := relu (-layer1Bal w t)

/-- Layer-1 ReLU gate detecting an `'a'` appearing after a `'b'` at position `t`. -/
def gateOrder (w : List Bool) (t : ℕ) : ℝ := relu (layer1SeenB w t + embV w t - 1)

/-- End-of-sequence ReLU absolute-value gate enforcing zero final balance. -/
def gateEnd (w : List Bool) : ℝ :=
  relu (layer1Bal w w.length) + relu (-layer1Bal w w.length)

/-- Layer-2 unnormalized violation sum for `Dyck-1` (exact `1 / (T + 1)` rejection margin). -/
def dyckScoreSum (w : List Bool) : ℝ :=
  (∑ t ∈ Finset.range (w.length + 1), gateDyck w t) + gateEnd w

/-- Layer-2 causally-averaged violation readout for `Dyck-1` (exact `1 / (T + 1)²` margin). -/
def dyckScore (w : List Bool) : ℝ :=
  causalAvg w.length (gateDyck w) + gateEnd w

/-- Layer-2 unnormalized violation sum for `a^n b^n` (exact `1 / (T + 1)` rejection margin). -/
def anbnScoreSum (w : List Bool) : ℝ :=
  (∑ t ∈ Finset.range (w.length + 1), gateDyck w t) +
  (∑ t ∈ Finset.range (w.length + 1), gateOrder w t) + gateEnd w

/-- Layer-2 causally-averaged violation readout for `a^n b^n` (exact `1 / (T + 1)²` margin). -/
def anbnScore (w : List Bool) : ℝ :=
  causalAvg w.length (gateDyck w) + causalAvg w.length (gateOrder w) + gateEnd w

private lemma listBal_eq_cast (w : List Bool) : listBal w = (listBalInt w : ℝ) := by
  induction w with
  | nil => simp [listBal, listBalInt]
  | cons b tl ih =>
    cases b <;> simp [listBal, listBalInt, tokVal, tokInt] at ih ⊢ <;> linarith

private lemma listBalInt_append (u v : List Bool) :
    listBalInt (u ++ v) = listBalInt u + listBalInt v := by
  simp [listBalInt, List.map_append, List.sum_append]

private lemma listBalInt_replicate_true (n : ℕ) :
    listBalInt (List.replicate n true) = (n : ℤ) := by
  simp [listBalInt, tokInt]

private lemma listBalInt_replicate_false (n : ℕ) :
    listBalInt (List.replicate n false) = -(n : ℤ) := by
  simp [listBalInt, tokInt]

private lemma sum_embBos (t : ℕ) : ∑ j ∈ Finset.range (t + 1), embBos j = 1 := by
  induction t with
  | zero => simp [embBos]
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    simp [embBos]

private lemma sum_embV_eq_listBal (w : List Bool) :
    ∀ t : ℕ, t ≤ w.length → ∑ j ∈ Finset.range (t + 1), embV w j = listBal (w.take t) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp [embV, listBal]
  | succ t ih =>
    intro ht
    rw [Finset.sum_range_succ, ih (by omega)]
    have htake : w.take (t + 1) = w.take t ++ [w[t]'(by omega)] := by
      simp only [List.take_add_one, List.getElem?_eq_getElem (by omega : t < w.length), Option.toList_some]
    unfold listBal
    rw [htake, List.map_append, List.sum_append]
    simp [embV, List.getElem?_eq_getElem (by omega : t < w.length)]

private lemma layer1Bal_eq (w : List Bool) (t : ℕ) (ht : t ≤ w.length) :
    layer1Bal w t = (listBalInt (w.take t) : ℝ) / ((t + 1 : ℕ) : ℝ) := by
  rw [layer1Bal, causalAvg, sum_embV_eq_listBal w t ht, listBal_eq_cast]

private lemma embB_nonneg (w : List Bool) (j : ℕ) : 0 ≤ embB w j := by
  cases j with
  | zero => simp [embB]
  | succ j =>
    cases h : w[j]? with
    | none => simp [embB, h]
    | some b => cases b <;> simp [embB, h, tokIsB]

private lemma embB_le_one (w : List Bool) (j : ℕ) : embB w j ≤ 1 := by
  cases j with
  | zero => simp [embB]
  | succ j =>
    cases h : w[j]? with
    | none => simp [embB, h]
    | some b => cases b <;> simp [embB, h, tokIsB]

private lemma layer1SeenB_nonneg (w : List Bool) (t : ℕ) : 0 ≤ layer1SeenB w t := by
  apply div_nonneg
  · exact Finset.sum_nonneg fun j _ => embB_nonneg w j
  · positivity

private lemma layer1SeenB_le_one (w : List Bool) (t : ℕ) : layer1SeenB w t ≤ 1 := by
  have hpos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  rw [layer1SeenB, causalAvg, div_le_one hpos]
  calc
    ∑ j ∈ Finset.range (t + 1), embB w j
        ≤ ∑ _j ∈ Finset.range (t + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ => embB_le_one w j
    _ = ((t + 1 : ℕ) : ℝ) := by simp

private lemma gateDyck_nonneg (w : List Bool) (t : ℕ) : 0 ≤ gateDyck w t := le_max_left _ _
private lemma gateOrder_nonneg (w : List Bool) (t : ℕ) : 0 ≤ gateOrder w t := le_max_left _ _
private lemma gateEnd_nonneg (w : List Bool) : 0 ≤ gateEnd w :=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

private lemma gateDyck_eq_zero_iff (w : List Bool) (t : ℕ) (ht : t ≤ w.length) :
    gateDyck w t = 0 ↔ 0 ≤ listBalInt (w.take t) := by
  rw [gateDyck, relu, max_eq_left_iff, neg_nonpos, layer1Bal_eq w t ht]
  have hpos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  rw [div_nonneg_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact_mod_cast h1
    · linarith
  · intro h
    left
    exact ⟨by exact_mod_cast h, hpos.le⟩

private lemma gateDyck_margin_of_neg (w : List Bool) (t : ℕ) (ht : t ≤ w.length)
    (hneg : ¬ 0 ≤ listBalInt (w.take t)) :
    1 / ((w.length + 1 : ℕ) : ℝ) ≤ gateDyck w t := by
  have hint : listBalInt (w.take t) ≤ -1 := by omega
  have hreal : (listBalInt (w.take t) : ℝ) ≤ -1 := by exact_mod_cast hint
  have htpos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have hleT : ((t + 1 : ℕ) : ℝ) ≤ ((w.length + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ ht)
  have h1 : 1 / ((w.length + 1 : ℕ) : ℝ) ≤ 1 / ((t + 1 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le htpos hleT
  have h2 : 1 / ((t + 1 : ℕ) : ℝ) ≤ -layer1Bal w t := by
    rw [layer1Bal_eq w t ht, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) htpos.le
  exact le_trans (le_trans h1 h2) (le_max_right _ _)

private lemma gateEnd_eq_zero_iff (w : List Bool) :
    gateEnd w = 0 ↔ listBalInt w = 0 := by
  have hpos : (0 : ℝ) < ((w.length + 1 : ℕ) : ℝ) := by positivity
  have habs : gateEnd w = |layer1Bal w w.length| := by
    unfold gateEnd relu
    rcases le_or_gt 0 (layer1Bal w w.length) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), add_zero, abs_of_nonneg h]
    · rw [max_eq_left h.le, max_eq_right (by linarith), zero_add, abs_of_neg h]
  rw [habs, abs_eq_zero, layer1Bal_eq w w.length le_rfl, List.take_length, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact_mod_cast h
    · linarith
  · intro h
    left
    exact_mod_cast h

private lemma gateEnd_margin_of_ne_zero (w : List Bool) (hne : listBalInt w ≠ 0) :
    1 / ((w.length + 1 : ℕ) : ℝ) ≤ gateEnd w := by
  have hpos : (0 : ℝ) < ((w.length + 1 : ℕ) : ℝ) := by positivity
  have habs : gateEnd w = |layer1Bal w w.length| := by
    unfold gateEnd relu
    rcases le_or_gt 0 (layer1Bal w w.length) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), add_zero, abs_of_nonneg h]
    · rw [max_eq_left h.le, max_eq_right (by linarith), zero_add, abs_of_neg h]
  rw [habs, layer1Bal_eq w w.length le_rfl, List.take_length, abs_div, abs_of_pos hpos]
  have hint : (1 : ℤ) ≤ |listBalInt w| := Int.one_le_abs hne
  have hreal : (1 : ℝ) ≤ |(listBalInt w : ℝ)| := by exact_mod_cast hint
  exact div_le_div_of_nonneg_right hreal hpos.le

private lemma gateOrder_zero (w : List Bool) : gateOrder w 0 = 0 := by
  have hle : layer1SeenB w 0 ≤ 1 := layer1SeenB_le_one w 0
  unfold gateOrder relu embV
  exact max_eq_left (by linarith)

private lemma gateOrder_succ_false (w : List Bool) (j : ℕ) (hj : j < w.length)
    (hf : w[j] = false) : gateOrder w (j + 1) = 0 := by
  have hle : layer1SeenB w (j + 1) ≤ 1 := layer1SeenB_le_one w (j + 1)
  unfold gateOrder relu
  have hv : embV w (j + 1) = -1 := by
    simp [embV, List.getElem?_eq_getElem hj, hf, tokVal]
  rw [hv]
  exact max_eq_left (by linarith)

private lemma gateOrder_succ_true_zero (w : List Bool) (j : ℕ) (hj : j < w.length)
    (ht : w[j] = true) (hprev : ∀ (i : ℕ) (_hi : i < j), w[i]'(by omega) = true) :
    gateOrder w (j + 1) = 0 := by
  have hv : embV w (j + 1) = 1 := by
    simp [embV, List.getElem?_eq_getElem hj, ht, tokVal]
  have hsum : ∑ k ∈ Finset.range (j + 2), embB w k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_lt : k < j + 2 := Finset.mem_range.mp hk
    cases k with
    | zero => simp [embB]
    | succ m =>
      have hm_le : m ≤ j := by omega
      have hwm : w[m]'(by omega) = true := by
        rcases eq_or_lt_of_le hm_le with rfl | hm_lt
        · exact ht
        · exact hprev m hm_lt
      simp [embB, List.getElem?_eq_getElem (by omega : m < w.length), hwm, tokIsB]
  unfold gateOrder relu
  rw [hv, layer1SeenB, causalAvg, hsum, zero_div]
  exact max_eq_left (by norm_num)

private lemma gateOrder_succ_true_margin (w : List Bool) (j i : ℕ) (hj : j < w.length)
    (hij : i < j) (ht : w[j] = true) (hf : w[i]'(by omega) = false) :
    1 / ((w.length + 1 : ℕ) : ℝ) ≤ gateOrder w (j + 1) := by
  have hv : embV w (j + 1) = 1 := by
    simp [embV, List.getElem?_eq_getElem hj, ht, tokVal]
  have hmem : i + 1 ∈ Finset.range (j + 2) := Finset.mem_range.mpr (by omega)
  have h1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range (j + 2), embB w k := by
    have hterm : embB w (i + 1) = 1 := by
      simp [embB, List.getElem?_eq_getElem (by omega : i < w.length), hf, tokIsB]
    calc
      (1 : ℝ) = embB w (i + 1) := hterm.symm
      _ ≤ ∑ k ∈ Finset.range (j + 2), embB w k :=
        Finset.single_le_sum (fun k _ => embB_nonneg w k) hmem
  have hpos : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
  have hleT : ((j + 2 : ℕ) : ℝ) ≤ ((w.length + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ w.length + 1)
  have havg : 1 / ((w.length + 1 : ℕ) : ℝ) ≤ layer1SeenB w (j + 1) := by
    calc
      1 / ((w.length + 1 : ℕ) : ℝ) ≤ 1 / ((j + 2 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hpos hleT
      _ ≤ (∑ k ∈ Finset.range (j + 2), embB w k) / ((j + 2 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right h1 hpos.le
  unfold gateOrder relu
  rw [hv]
  exact le_trans havg (by simp [le_max_right (0 : ℝ) (layer1SeenB w (j + 1))])

private lemma list_eq_replicate_append_of_no_inv :
    ∀ w : List Bool,
      (∀ i j : ℕ, i < j → (hi : i < w.length) → (hj : j < w.length) →
        ¬(w[i]'hi = false ∧ w[j]'hj = true)) →
      ∃ p q : ℕ, w = List.replicate p true ++ List.replicate q false
  | [], _ => ⟨0, 0, rfl⟩
  | true :: tl, hno => by
    have htl : ∀ i j : ℕ, i < j → (hi : i < tl.length) → (hj : j < tl.length) →
        ¬(tl[i]'hi = false ∧ tl[j]'hj = true) := by
      intro i j hij hi hj
      exact hno (i + 1) (j + 1) (by omega) (by simp; omega) (by simp; omega)
    obtain ⟨p, q, hpq⟩ := list_eq_replicate_append_of_no_inv tl htl
    exact ⟨p + 1, q, by simp [List.replicate_succ, hpq]⟩
  | false :: tl, hno => by
    have hall : ∀ b ∈ tl, b = false := by
      intro b hb
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      by_contra hbf
      have hbt : tl[j]'hj = true := by
        cases hval : tl[j]'hj
        · exact absurd hval hbf
        · rfl
      exact hno 0 (j + 1) (by omega) (by simp) (by simp; omega) ⟨rfl, hbt⟩
    refine ⟨0, tl.length + 1, ?_⟩
    rw [List.replicate_zero, List.nil_append, List.replicate_succ]
    congr 1
    exact List.eq_replicate_iff.mpr ⟨rfl, hall⟩

private lemma isDyck1_anbn_pair (n : ℕ) :
    isDyck1 (List.replicate n true ++ List.replicate n false) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    by_cases hkn : k ≤ n
    · have htake : (List.replicate n true ++ List.replicate n false).take k =
          List.replicate k true := by
        rw [List.take_append_of_le_length (by simp [hkn]), List.take_replicate, Nat.min_eq_left hkn]
      rw [htake, listBalInt_replicate_true]
      omega
    · have htake : (List.replicate n true ++ List.replicate n false).take k =
          List.replicate n true ++ List.replicate (k - n) false := by
        have hk_le : k - n ≤ n := by simp at hk; omega
        rw [List.take_append, List.take_replicate, List.length_replicate, List.take_replicate,
          Nat.min_eq_right (by omega : n ≤ k), Nat.min_eq_left hk_le]
      rw [htake, listBalInt_append, listBalInt_replicate_true, listBalInt_replicate_false]
      simp at hk
      omega
  · rw [listBalInt_append, listBalInt_replicate_true, listBalInt_replicate_false]
    omega

private lemma not_isDyck1_of_ne (i j : ℕ) (hne : i ≠ j) :
    ¬ isDyck1 (List.replicate i true ++ List.replicate j false) := by
  intro ⟨_, hbal⟩
  rw [listBalInt_append, listBalInt_replicate_true, listBalInt_replicate_false] at hbal
  omega

private lemma not_isAnBn_of_ne (i j : ℕ) (hne : i ≠ j) :
    ¬ isAnBn (List.replicate i true ++ List.replicate j false) := by
  rintro ⟨n, hn⟩
  have hbal := congrArg listBalInt hn
  rw [listBalInt_append, listBalInt_replicate_true, listBalInt_replicate_false,
    listBalInt_append, listBalInt_replicate_true, listBalInt_replicate_false] at hbal
  omega

private lemma no_fsa_for_balance_language (L : List Bool → Prop)
    (hpos : ∀ n : ℕ, L (List.replicate n true ++ List.replicate n false))
    (hneg : ∀ i j : ℕ, i ≠ j → ¬ L (List.replicate i true ++ List.replicate j false))
    (Q : ℕ) (step : Fin Q → Bool → Fin Q) (q₀ : Fin Q) (accept : Fin Q → Bool) :
    ¬ (∀ w : List Bool, accept (w.foldl step q₀) = true ↔ L w) := by
  intro hrec
  let f : Fin (Q + 1) → Fin Q := fun i => (List.replicate i.val true).foldl step q₀
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
  have hsame : (List.replicate i.val true ++ List.replicate i.val false).foldl step q₀ =
               (List.replicate j.val true ++ List.replicate i.val false).foldl step q₀ := by
    simp only [List.foldl_append]
    exact congrArg (fun q => (List.replicate i.val false).foldl step q) hfeq
  have hacc_i : accept ((List.replicate i.val true ++ List.replicate i.val false).foldl step q₀) = true :=
    (hrec _).mpr (hpos i.val)
  have hacc_j : accept ((List.replicate j.val true ++ List.replicate i.val false).foldl step q₀) = true :=
    hsame ▸ hacc_i
  exact hneg j.val i.val hne ((hrec _).mp hacc_j)

/-- **Theorem 1 (2-Layer Causal Uniform-Attention `Dyck-1` & `a^n b^n` vs. Finite-State Automata)**:
The constant-width 2-layer causal uniform-attention + `<BOS>` + ReLU network satisfies:
1. Exact `<BOS>` denominator weight `layer1Bos t = 1 / (t + 1)` at every position `t`.
2. Exact recognition of `Dyck-1` (`dyckScore w = 0 ↔ isDyck1 w`) for arbitrary length `T = w.length`,
   with exact margin `≥ 1 / (T + 1)` for `dyckScoreSum` (and Layer-1 gates) and `≥ 1 / (T + 1)²` for
   the Layer-2 causally-averaged `dyckScore`.
3. Exact recognition of `a^n b^n` (`anbnScore w = 0 ↔ isAnBn w`) for arbitrary length `T = w.length`,
   with exact margin `≥ 1 / (T + 1)` for `anbnScoreSum` and `≥ 1 / (T + 1)²` for `anbnScore`.
4. No `Q`-state deterministic finite automaton / finite-state RNN (for any `Q : ℕ`) can recognize
   either `Dyck-1` or `a^n b^n`. -/
theorem causal_attention_dyck1_anbn_vs_fsa :
    (∀ t : ℕ, layer1Bos t = 1 / ((t + 1 : ℕ) : ℝ)) ∧
    (∀ w : List Bool,
      (dyckScore w = 0 ↔ isDyck1 w) ∧
      (dyckScoreSum w = 0 ↔ isDyck1 w) ∧
      (¬ isDyck1 w →
        1 / ((w.length + 1 : ℕ) : ℝ) ≤ dyckScoreSum w ∧
        1 / (((w.length + 1 : ℕ) : ℝ) ^ 2) ≤ dyckScore w)) ∧
    (∀ w : List Bool,
      (anbnScore w = 0 ↔ isAnBn w) ∧
      (anbnScoreSum w = 0 ↔ isAnBn w) ∧
      (¬ isAnBn w →
        1 / ((w.length + 1 : ℕ) : ℝ) ≤ anbnScoreSum w ∧
        1 / (((w.length + 1 : ℕ) : ℝ) ^ 2) ≤ anbnScore w)) ∧
    (∀ (Q : ℕ) (step : Fin Q → Bool → Fin Q) (q₀ : Fin Q) (accept : Fin Q → Bool),
      ¬ (∀ w : List Bool, accept (w.foldl step q₀) = true ↔ isDyck1 w) ∧
      ¬ (∀ w : List Bool, accept (w.foldl step q₀) = true ↔ isAnBn w)) := by
  have hTge1 : ∀ w : List Bool, (1 : ℝ) ≤ ((w.length + 1 : ℕ) : ℝ) := fun w => by exact_mod_cast Nat.succ_pos w.length
  have hdiv_sq_le : ∀ w : List Bool, 1 / (((w.length + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / ((w.length + 1 : ℕ) : ℝ) := fun w =>
    one_div_le_one_div_of_le (by positivity) (by nlinarith [hTge1 w])
  have hdyck_all : ∀ w : List Bool,
      (dyckScore w = 0 ↔ isDyck1 w) ∧
      (dyckScoreSum w = 0 ↔ isDyck1 w) ∧
      (¬ isDyck1 w →
        1 / ((w.length + 1 : ℕ) : ℝ) ≤ dyckScoreSum w ∧
        1 / (((w.length + 1 : ℕ) : ℝ) ^ 2) ≤ dyckScore w) := by
    intro w
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range (w.length + 1), gateDyck w t :=
      Finset.sum_nonneg fun t _ => gateDyck_nonneg w t
    have havg_nn : 0 ≤ causalAvg w.length (gateDyck w) :=
      div_nonneg hsum_nn (by positivity)
    have hend_nn : 0 ≤ gateEnd w := gateEnd_nonneg w
    have hmargin : ¬ isDyck1 w →
        1 / ((w.length + 1 : ℕ) : ℝ) ≤ dyckScoreSum w ∧
        1 / (((w.length + 1 : ℕ) : ℝ) ^ 2) ≤ dyckScore w := by
      intro hnot
      unfold isDyck1 at hnot
      by_cases hend : listBalInt w = 0
      · have hpref : ∃ t : ℕ, t ≤ w.length ∧ ¬ 0 ≤ listBalInt (w.take t) := by
          by_contra h
          push_neg at h
          exact hnot ⟨h, hend⟩
        obtain ⟨t, ht, hneg⟩ := hpref
        have hg : 1 / ((w.length + 1 : ℕ) : ℝ) ≤ gateDyck w t := gateDyck_margin_of_neg w t ht hneg
        have hmem : t ∈ Finset.range (w.length + 1) := Finset.mem_range.mpr (by omega)
        have hs : 1 / ((w.length + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.range (w.length + 1), gateDyck w k :=
          le_trans hg (Finset.single_le_sum (fun k _ => gateDyck_nonneg w k) hmem)
        have ha : 1 / (((w.length + 1 : ℕ) : ℝ) ^ 2) ≤ causalAvg w.length (gateDyck w) := by
          unfold causalAvg
          have hTpos : (0 : ℝ) < ((w.length + 1 : ℕ) : ℝ) := by positivity
          calc
            1 / (((w.length + 1 : ℕ) : ℝ) ^ 2)
                = (1 / ((w.length + 1 : ℕ) : ℝ)) / ((w.length + 1 : ℕ) : ℝ) := by ring
            _ ≤ (∑ k ∈ Finset.range (w.length + 1), gateDyck w k) / ((w.length + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hs hTpos.le
        exact ⟨by unfold dyckScoreSum; linarith, by unfold dyckScore; linarith⟩
      · have hg := gateEnd_margin_of_ne_zero w hend
        exact ⟨by unfold dyckScoreSum; linarith, by unfold dyckScore; linarith [hdiv_sq_le w]⟩
    have hiff_sum : dyckScoreSum w = 0 ↔ isDyck1 w := by
      constructor
      · intro h0
        by_contra hnot
        have hm := (hmargin hnot).1
        have hpos : (0 : ℝ) < 1 / ((w.length + 1 : ℕ) : ℝ) := by positivity
        linarith
      · intro ⟨hpref, hend⟩
        unfold dyckScoreSum
        rw [(gateEnd_eq_zero_iff w).mpr hend, add_zero]
        refine Finset.sum_eq_zero fun t ht => ?_
        have ht_le : t ≤ w.length := by have := Finset.mem_range.mp ht; omega
        exact (gateDyck_eq_zero_iff w t ht_le).mpr (hpref t ht_le)
    have hiff_avg : dyckScore w = 0 ↔ isDyck1 w := by
      constructor
      · intro h0
        by_contra hnot
        have hm := (hmargin hnot).2
        have hpos : (0 : ℝ) < 1 / (((w.length + 1 : ℕ) : ℝ) ^ 2) := by positivity
        linarith
      · intro hd
        have hs0 := hiff_sum.mpr hd
        unfold dyckScoreSum at hs0
        have hsum0 : ∑ t ∈ Finset.range (w.length + 1), gateDyck w t = 0 := by linarith
        have hend0 : gateEnd w = 0 := by linarith
        unfold dyckScore causalAvg
        rw [hsum0, zero_div, hend0, add_zero]
    exact ⟨hiff_avg, hiff_sum, hmargin⟩
  have hanbn_all : ∀ w : List Bool,
      (anbnScore w = 0 ↔ isAnBn w) ∧
      (anbnScoreSum w = 0 ↔ isAnBn w) ∧
      (¬ isAnBn w →
        1 / ((w.length + 1 : ℕ) : ℝ) ≤ anbnScoreSum w ∧
        1 / (((w.length + 1 : ℕ) : ℝ) ^ 2) ≤ anbnScore w) := by
    intro w
    have hD_nn : 0 ≤ ∑ t ∈ Finset.range (w.length + 1), gateDyck w t :=
      Finset.sum_nonneg fun t _ => gateDyck_nonneg w t
    have hM_nn : 0 ≤ ∑ t ∈ Finset.range (w.length + 1), gateOrder w t :=
      Finset.sum_nonneg fun t _ => gateOrder_nonneg w t
    have hDa_nn : 0 ≤ causalAvg w.length (gateDyck w) := div_nonneg hD_nn (by positivity)
    have hMa_nn : 0 ≤ causalAvg w.length (gateOrder w) := div_nonneg hM_nn (by positivity)
    have hend_nn : 0 ≤ gateEnd w := gateEnd_nonneg w
    have hmargin : ¬ isAnBn w →
        1 / ((w.length + 1 : ℕ) : ℝ) ≤ anbnScoreSum w ∧
        1 / (((w.length + 1 : ℕ) : ℝ) ^ 2) ≤ anbnScore w := by
      intro hnot
      by_cases hdyck : isDyck1 w
      · have hinv : ∃ i j : ℕ, i < j ∧ ∃ (hi : i < w.length) (hj : j < w.length),
            w[i]'hi = false ∧ w[j]'hj = true := by
          by_contra hno
          push_neg at hno
          obtain ⟨p, q, hpq⟩ := list_eq_replicate_append_of_no_inv w (fun i j hij hi hj h => hno i j hij hi hj h.1 h.2)
          have hbal := hdyck.2
          rw [hpq, listBalInt_append, listBalInt_replicate_true, listBalInt_replicate_false] at hbal
          have hpeq : p = q := by omega
          exact hnot ⟨p, hpeq ▸ hpq⟩
        obtain ⟨i, j, hij, hi, hj, hf, ht⟩ := hinv
        have hg : 1 / ((w.length + 1 : ℕ) : ℝ) ≤ gateOrder w (j + 1) :=
          gateOrder_succ_true_margin w j i hj hij ht hf
        have hmem : j + 1 ∈ Finset.range (w.length + 1) := Finset.mem_range.mpr (by omega)
        have hs : 1 / ((w.length + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.range (w.length + 1), gateOrder w k :=
          le_trans hg (Finset.single_le_sum (fun k _ => gateOrder_nonneg w k) hmem)
        have ha : 1 / (((w.length + 1 : ℕ) : ℝ) ^ 2) ≤ causalAvg w.length (gateOrder w) := by
          unfold causalAvg
          have hTpos : (0 : ℝ) < ((w.length + 1 : ℕ) : ℝ) := by positivity
          calc
            1 / (((w.length + 1 : ℕ) : ℝ) ^ 2)
                = (1 / ((w.length + 1 : ℕ) : ℝ)) / ((w.length + 1 : ℕ) : ℝ) := by ring
            _ ≤ (∑ k ∈ Finset.range (w.length + 1), gateOrder w k) / ((w.length + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hs hTpos.le
        exact ⟨by unfold anbnScoreSum; linarith, by unfold anbnScore; linarith⟩
      · have hd := (hdyck_all w).2.2 hdyck
        exact ⟨by unfold anbnScoreSum dyckScoreSum at *; linarith,
               by unfold anbnScore dyckScore at *; linarith⟩
    have hiff_sum : anbnScoreSum w = 0 ↔ isAnBn w := by
      constructor
      · intro h0
        by_contra hnot
        have hm := (hmargin hnot).1
        have hpos : (0 : ℝ) < 1 / ((w.length + 1 : ℕ) : ℝ) := by positivity
        linarith
      · rintro ⟨n, rfl⟩
        have hdyck0 : dyckScoreSum (List.replicate n true ++ List.replicate n false) = 0 :=
          (hdyck_all _).2.1.mpr (isDyck1_anbn_pair n)
        have hM0 : ∑ t ∈ Finset.range ((List.replicate n true ++ List.replicate n false).length + 1),
            gateOrder (List.replicate n true ++ List.replicate n false) t = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          have ht_le : t ≤ (List.replicate n true ++ List.replicate n false).length := by
            have := Finset.mem_range.mp ht; omega
          cases t with
          | zero => exact gateOrder_zero _
          | succ j =>
            have hj : j < (List.replicate n true ++ List.replicate n false).length := by omega
            by_cases hjn : j < n
            · apply gateOrder_succ_true_zero _ j hj
              · rw [List.getElem_append_left (by simp [hjn])]; simp
              · intro i hij
                rw [List.getElem_append_left (by simp; omega)]; simp
            · apply gateOrder_succ_false _ j hj
              rw [List.getElem_append_right (by simp; omega)]; simp
        unfold anbnScoreSum
        unfold dyckScoreSum at hdyck0
        linarith
    have hiff_avg : anbnScore w = 0 ↔ isAnBn w := by
      constructor
      · intro h0
        by_contra hnot
        have hm := (hmargin hnot).2
        have hpos : (0 : ℝ) < 1 / (((w.length + 1 : ℕ) : ℝ) ^ 2) := by positivity
        linarith
      · intro ha
        have hs0 := hiff_sum.mpr ha
        unfold anbnScoreSum at hs0
        have hD0 : ∑ t ∈ Finset.range (w.length + 1), gateDyck w t = 0 := by linarith
        have hM0 : ∑ t ∈ Finset.range (w.length + 1), gateOrder w t = 0 := by linarith
        have hend0 : gateEnd w = 0 := by linarith
        unfold anbnScore causalAvg
        rw [hD0, hM0, hend0, zero_div, add_zero, add_zero]
    exact ⟨hiff_avg, hiff_sum, hmargin⟩
  refine ⟨?_, hdyck_all, hanbn_all, ?_⟩
  · intro t
    rw [layer1Bos, causalAvg, sum_embBos]
  · intro Q step q₀ accept
    exact ⟨no_fsa_for_balance_language isDyck1 isDyck1_anbn_pair not_isDyck1_of_ne Q step q₀ accept,
           no_fsa_for_balance_language isAnBn (fun n => ⟨n, rfl⟩) not_isAnBn_of_ne Q step q₀ accept⟩

/-! ### Section 2: Associative Recall Bottleneck & Walsh–Hadamard `IP₂` Lindsey Lower Bound -/

/-- Set of `k`-pair Boolean KV assignments jointly exactly recalled by an `M`-state bottleneck. -/
def kvExactRecallGood {k M : ℕ}
    (enc : (Fin k → Bool) → Fin M) (dec : Fin M → Fin k → Bool) : Finset (Fin k → Bool) :=
  Finset.univ.filter (fun v => dec (enc v) = v)

/-- 1-layer softmax attention weight on the matching key with query-key logit `β` (`0` on `k - 1`
non-matching keys). -/
def softmaxMatchWeight (k : ℕ) (β : ℝ) : ℝ :=
  Real.exp β / (Real.exp β + ((k : ℝ) - 1))

/-- Binary inner product count `∑ i, [x_i ∧ y_i]` on `Fin k → Bool`. -/
def ip2 {k : ℕ} (x y : Fin k → Bool) : ℕ :=
  ∑ i : Fin k, if (x i && y i) then 1 else 0

/-- The `2^k × 2^k` Walsh–Hadamard `IP₂` sign matrix `H_k(x, y) = (-1)^{⟨x, y⟩}`. -/
def hadamard (k : ℕ) : Matrix (Fin k → Bool) (Fin k → Bool) ℝ :=
  Matrix.of fun x y => (-1 : ℝ) ^ ip2 x y

private lemma card_bool_fun (k : ℕ) : Fintype.card (Fin k → Bool) = 2 ^ k := by
  simp [Fintype.card_pi, Fintype.card_bool]

private lemma hadamard_transpose (k : ℕ) : (hadamard k).transpose = hadamard k := by
  ext x y
  simp only [Matrix.transpose_apply, hadamard, Matrix.of_apply, ip2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Bool.and_comm]

private lemma ip2_update_flip {k : ℕ} (x y z : Fin k → Bool) (i₀ : Fin k) (hne : x i₀ ≠ y i₀) :
    (-1 : ℝ) ^ (ip2 x (Function.update z i₀ (!z i₀)) + ip2 y (Function.update z i₀ (!z i₀))) =
    -((-1 : ℝ) ^ (ip2 x z + ip2 y z)) := by
  let f : (Fin k → Bool) → (Fin k → Bool) → Fin k → ℕ :=
    fun a b i => if (a i && b i) then 1 else 0
  have hsplit : ∀ (a b : Fin k → Bool),
      ip2 a b = f a b i₀ + ∑ i ∈ Finset.univ.erase i₀, f a b i := by
    intro a b
    exact (Finset.add_sum_erase Finset.univ (f a b) (Finset.mem_univ i₀)).symm
  have hrest : ∀ (a : Fin k → Bool),
      ∑ i ∈ Finset.univ.erase i₀, f a (Function.update z i₀ (!z i₀)) i =
      ∑ i ∈ Finset.univ.erase i₀, f a z i := by
    intro a
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_ne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    simp [f, Function.update_of_ne hi_ne]
  rw [hsplit x _, hsplit y _, hsplit x z, hsplit y z, hrest x, hrest y]
  have hrearr1 : f x (Function.update z i₀ (!z i₀)) i₀ +
      ∑ i ∈ Finset.univ.erase i₀, f x z i +
      (f y (Function.update z i₀ (!z i₀)) i₀ + ∑ i ∈ Finset.univ.erase i₀, f y z i) =
      (f x (Function.update z i₀ (!z i₀)) i₀ + f y (Function.update z i₀ (!z i₀)) i₀) +
      (∑ i ∈ Finset.univ.erase i₀, f x z i + ∑ i ∈ Finset.univ.erase i₀, f y z i) := by omega
  have hrearr2 : f x z i₀ + ∑ i ∈ Finset.univ.erase i₀, f x z i +
      (f y z i₀ + ∑ i ∈ Finset.univ.erase i₀, f y z i) =
      (f x z i₀ + f y z i₀) +
      (∑ i ∈ Finset.univ.erase i₀, f x z i + ∑ i ∈ Finset.univ.erase i₀, f y z i) := by omega
  rw [hrearr1, hrearr2,
    pow_add (-1 : ℝ) (f x (Function.update z i₀ (!z i₀)) i₀ + f y (Function.update z i₀ (!z i₀)) i₀),
    pow_add (-1 : ℝ) (f x z i₀ + f y z i₀)]
  have hflip0 : (-1 : ℝ) ^ (f x (Function.update z i₀ (!z i₀)) i₀ + f y (Function.update z i₀ (!z i₀)) i₀) =
      -((-1 : ℝ) ^ (f x z i₀ + f y z i₀)) := by
    cases hx : x i₀ <;> cases hy : y i₀ <;> cases hz : z i₀
    · exact absurd (hx.trans hy.symm) hne
    · exact absurd (hx.trans hy.symm) hne
    · simp [f, Function.update_self, hx, hy, hz]
    · simp [f, Function.update_self, hx, hy, hz]
    · simp [f, Function.update_self, hx, hy, hz]
    · simp [f, Function.update_self, hx, hy, hz]
    · exact absurd (hx.trans hy.symm) hne
    · exact absurd (hx.trans hy.symm) hne
  rw [hflip0]
  ring

private lemma hadamard_gram (k : ℕ) :
    (hadamard k).transpose * hadamard k = ((2 ^ k : ℕ) : ℝ) • (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℝ) := by
  ext x y
  rw [Matrix.mul_apply, hadamard_transpose]
  simp only [hadamard, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, mul_one]
    calc
      ∑ z : Fin k → Bool, (-1 : ℝ) ^ ip2 x z * (-1 : ℝ) ^ ip2 z x
          = ∑ _z : Fin k → Bool, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              have hcomm_zx : ip2 z x = ip2 x z := by
                unfold ip2; refine Finset.sum_congr rfl fun i _ => by rw [Bool.and_comm]
              rw [hcomm_zx, ← pow_add, ← two_mul, pow_mul]
              norm_num
      _ = ((2 ^ k : ℕ) : ℝ) := by simp
  · simp only [hxy, ↓reduceIte, mul_zero]
    have hex : ∃ i₀ : Fin k, x i₀ ≠ y i₀ := Function.ne_iff.mp hxy
    obtain ⟨i₀, hi₀⟩ := hex
    let flip : (Fin k → Bool) → (Fin k → Bool) := fun z => Function.update z i₀ (!z i₀)
    have hinv : Function.Involutive flip := by
      intro z
      ext i
      by_cases hi : i = i₀
      · subst hi; simp [flip]
      · simp [flip, hi]
    let e : (Fin k → Bool) ≃ (Fin k → Bool) :=
      { toFun := flip, invFun := flip, left_inv := hinv, right_inv := hinv }
    have hsum_eq : ∑ z : Fin k → Bool, (-1 : ℝ) ^ (ip2 x z + ip2 y z) =
        -(∑ z : Fin k → Bool, (-1 : ℝ) ^ (ip2 x z + ip2 y z)) := by
      calc
        ∑ z : Fin k → Bool, (-1 : ℝ) ^ (ip2 x z + ip2 y z)
            = ∑ z : Fin k → Bool, (-1 : ℝ) ^ (ip2 x (e z) + ip2 y (e z)) :=
              (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
        _ = ∑ z : Fin k → Bool, -((-1 : ℝ) ^ (ip2 x z + ip2 y z)) := by
              refine Finset.sum_congr rfl fun z _ => ip2_update_flip x y z i₀ hi₀
        _ = -(∑ z : Fin k → Bool, (-1 : ℝ) ^ (ip2 x z + ip2 y z)) := by
              exact Finset.sum_neg_distrib (f := fun z : Fin k → Bool => (-1 : ℝ) ^ (ip2 x z + ip2 y z))
    have hpow : ∑ z : Fin k → Bool, (-1 : ℝ) ^ ip2 x z * (-1 : ℝ) ^ ip2 y z =
        ∑ z : Fin k → Bool, (-1 : ℝ) ^ (ip2 x z + ip2 y z) := by
      refine Finset.sum_congr rfl fun z _ => (pow_add _ _ _).symm
    have hcomm : ∑ z : Fin k → Bool, (-1 : ℝ) ^ ip2 x z * (-1 : ℝ) ^ ip2 z y =
        ∑ z : Fin k → Bool, (-1 : ℝ) ^ ip2 x z * (-1 : ℝ) ^ ip2 y z := by
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 2
      unfold ip2
      refine Finset.sum_congr rfl fun i _ => by rw [Bool.and_comm]
    rw [hcomm, hpow]
    linarith

private lemma hadamard_lindsey (k : ℕ) (u v : (Fin k → Bool) → ℝ) :
    (∑ x : Fin k → Bool, ∑ y : Fin k → Bool, u x * hadamard k x y * v y) ^ 2 ≤
      ((2 ^ k : ℕ) : ℝ) * (∑ x : Fin k → Bool, u x ^ 2) * (∑ y : Fin k → Bool, v y ^ 2) := by
  have hlhs : ∑ x : Fin k → Bool, ∑ y : Fin k → Bool, u x * hadamard k x y * v y =
      ∑ x : Fin k → Bool, u x * (∑ y : Fin k → Bool, hadamard k x y * v y) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hlhs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u
    (fun x => ∑ y : Fin k → Bool, hadamard k x y * v y)
  have hnorm : ∑ x : Fin k → Bool, (∑ y : Fin k → Bool, hadamard k x y * v y) ^ 2 =
      ((2 ^ k : ℕ) : ℝ) * ∑ y : Fin k → Bool, v y ^ 2 := by
    have hgram := hadamard_gram k
    have hexp : ∑ x : Fin k → Bool, (∑ y : Fin k → Bool, hadamard k x y * v y) ^ 2 =
        ∑ y : Fin k → Bool, ∑ z : Fin k → Bool,
          v y * v z * (((hadamard k).transpose * hadamard k) y z) := by
      calc
        ∑ x : Fin k → Bool, (∑ y : Fin k → Bool, hadamard k x y * v y) ^ 2
            = ∑ x : Fin k → Bool, ∑ y : Fin k → Bool, ∑ z : Fin k → Bool,
                v y * v z * ((hadamard k).transpose y x * hadamard k x z) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => by
                simp only [Matrix.transpose_apply]; ring
        _ = ∑ y : Fin k → Bool, ∑ x : Fin k → Bool, ∑ z : Fin k → Bool,
              v y * v z * ((hadamard k).transpose y x * hadamard k x z) := Finset.sum_comm
        _ = ∑ y : Fin k → Bool, ∑ z : Fin k → Bool, ∑ x : Fin k → Bool,
              v y * v z * ((hadamard k).transpose y x * hadamard k x z) := by
              refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
        _ = ∑ y : Fin k → Bool, ∑ z : Fin k → Bool,
              v y * v z * (((hadamard k).transpose * hadamard k) y z) := by
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
              rw [← Finset.mul_sum, Matrix.mul_apply]
    rw [hexp, hgram]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hnorm] at hcs
  linarith

private lemma one_way_stochastic_ip2_bound (k M : ℕ) (p : ℝ) (hp : 1 / 2 ≤ p)
    (q : (Fin k → Bool) → Fin M → ℝ) (out : Fin M → (Fin k → Bool) → ℝ)
    (hq_nn : ∀ x m, 0 ≤ q x m) (hq_sum : ∀ x, ∑ m : Fin M, q x m = 1)
    (hout_bd : ∀ m y, |out m y| ≤ 1)
    (hcorr : (2 * p - 1) * (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
      ∑ x : Fin k → Bool, ∑ y : Fin k → Bool, hadamard k x y * (∑ m : Fin M, q x m * out m y)) :
    (2 * p - 1) ^ 2 * ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ) := by
  set N : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hNpos : 0 < N := by positivity
  let term : Fin M → ℝ := fun m =>
    ∑ x : Fin k → Bool, ∑ y : Fin k → Bool, q x m * hadamard k x y * out m y
  have hswap : ∑ x : Fin k → Bool, ∑ y : Fin k → Bool,
      hadamard k x y * (∑ m : Fin M, q x m * out m y) = ∑ m : Fin M, term m := by
    calc
      ∑ x, ∑ y, hadamard k x y * (∑ m, q x m * out m y)
          = ∑ x, ∑ y, ∑ m, q x m * hadamard k x y * out m y := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ x, ∑ m, ∑ y, q x m * hadamard k x y * out m y :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ m, ∑ x, ∑ y, q x m * hadamard k x y * out m y := Finset.sum_comm
  have hterm_sq : ∀ m : Fin M, (term m) ^ 2 ≤ N ^ 2 * ∑ x : Fin k → Bool, q x m := by
    intro m
    have hL := hadamard_lindsey k (fun x => q x m) (out m)
    have hq_sq : ∑ x : Fin k → Bool, (q x m) ^ 2 ≤ ∑ x : Fin k → Bool, q x m := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hle1 : q x m ≤ 1 := by
        calc q x m ≤ ∑ m' : Fin M, q x m' :=
              Finset.single_le_sum (fun m' _ => hq_nn x m') (Finset.mem_univ m)
          _ = 1 := hq_sum x
      nlinarith [hq_nn x m]
    have hout_sq : ∑ y : Fin k → Bool, (out m y) ^ 2 ≤ N := by
      calc ∑ y : Fin k → Bool, (out m y) ^ 2
          ≤ ∑ _y : Fin k → Bool, (1 : ℝ) := by
            refine Finset.sum_le_sum fun y _ => ?_
            have := abs_le.mp (hout_bd m y)
            nlinarith
        _ = N := by simp [N]
    have hq_sum_nn : 0 ≤ ∑ x : Fin k → Bool, q x m := Finset.sum_nonneg fun x _ => hq_nn x m
    have hout_sq_nn : 0 ≤ ∑ y : Fin k → Bool, (out m y) ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
    have hq_sq_nn : 0 ≤ ∑ x : Fin k → Bool, (q x m) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    calc (term m) ^ 2
        ≤ N * (∑ x, (q x m) ^ 2) * (∑ y, (out m y) ^ 2) := hL
      _ ≤ N * (∑ x, q x m) * N := by
          have h1 : N * (∑ x, (q x m) ^ 2) ≤ N * (∑ x, q x m) :=
            mul_le_mul_of_nonneg_left hq_sq hNpos.le
          exact mul_le_mul h1 hout_sq hout_sq_nn (mul_nonneg hNpos.le hq_sum_nn)
      _ = N ^ 2 * ∑ x, q x m := by ring
  have hcs_m := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
    (fun _ => (1 : ℝ)) term
  have hsum_q : ∑ m : Fin M, ∑ x : Fin k → Bool, q x m = N := by
    rw [Finset.sum_comm]
    simp [hq_sum, N]
  have hsum_term_sq : ∑ m : Fin M, (term m) ^ 2 ≤ N ^ 3 := by
    calc ∑ m : Fin M, (term m) ^ 2
        ≤ ∑ m : Fin M, N ^ 2 * ∑ x : Fin k → Bool, q x m := Finset.sum_le_sum fun m _ => hterm_sq m
      _ = N ^ 2 * ∑ m : Fin M, ∑ x : Fin k → Bool, q x m := (Finset.mul_sum _ _ _).symm
      _ = N ^ 3 := by rw [hsum_q]; ring
  have hlhs_nn : 0 ≤ (2 * p - 1) * N ^ 2 := mul_nonneg (by linarith) (sq_nonneg N)
  have hcorr_sq : ((2 * p - 1) * N ^ 2) ^ 2 ≤ (∑ m : Fin M, term m) ^ 2 := by
    rw [hswap] at hcorr
    nlinarith
  have htot : ((2 * p - 1) * N ^ 2) ^ 2 ≤ (M : ℝ) * N ^ 3 := by
    have h1 : (∑ m : Fin M, term m) ^ 2 ≤ (M : ℝ) * ∑ m : Fin M, (term m) ^ 2 := by
      simpa using hcs_m
    have h2 : (M : ℝ) * ∑ m : Fin M, (term m) ^ 2 ≤ (M : ℝ) * N ^ 3 :=
      mul_le_mul_of_nonneg_left hsum_term_sq (Nat.cast_nonneg M)
    linarith
  have hN3 : 0 < N ^ 3 := pow_pos hNpos 3
  have hrew : ((2 * p - 1) * N ^ 2) ^ 2 = (2 * p - 1) ^ 2 * N * N ^ 3 := by ring
  rw [hrew] at htot
  exact le_of_mul_le_mul_right htot hN3

/-- **Theorem 2 (Associative Recall Bottleneck vs. Softmax Attention & `IP₂` Lindsey Lower Bound)**:
1. Any `M`-state bottleneck `(enc, dec)` jointly recalling `k` Boolean KV pairs succeeds on at most
   `M` of the `2^k` assignments (accuracy `≤ M / 2^k`; full recall requires `M ≥ 2^k`).
2. 1-layer softmax attention with matching logit `β` hits weight `e^β / (e^β + k - 1)`, reaching
   `≥ 1 - δ` for `β ≥ log((k-1)(1-δ)/δ)` (`k ≥ 2, δ ∈ (0, 1)`) and `≥ 2/3` (`> 1/2`) at `β = log(2k)`.
3. The `2^k × 2^k` Walsh–Hadamard `IP₂` matrix is symmetric, satisfies `H_kᵀ H_k = 2^k I`, has full
   rank `2^k`, and obeys Lindsey's inequality `(uᵀ H_k v)² ≤ 2^k ‖u‖₂² ‖v‖₂²`.
4. Any randomized 1-way `M`-message protocol (shared randomness `μ` over stochastic Alice/Bob
   strategies) with correlation `≥ (2p - 1) · 2^{2k}` (`p ≥ 1/2`) requires **`M ≥ (2p - 1)² · 2^k`**
   (with explicit deterministic sign-matching corollary).
5. Any bilinear attention approximator `⟪a(x), b(y)⟫` of arbitrary embedding dimension `r` with
   `‖a(x)‖₂ ≤ A, ‖b(y)‖₂ ≤ B` and correlation `≥ (2p - 1) · 2^{2k}` (`p ≥ 1/2`) requires
   **`A · B ≥ (2p - 1) · √(2^k)`**. -/
private lemma hadamard_rank (k : ℕ) : (hadamard k).rank = 2 ^ k := by
  have hNpos : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  have hmul_inv : hadamard k * ((((2 ^ k : ℕ) : ℝ)⁻¹) • hadamard k) = 1 := by
    rw [Matrix.mul_smul]
    have hsq : hadamard k * hadamard k = ((2 ^ k : ℕ) : ℝ) • 1 := by
      have hg := hadamard_gram k
      rwa [hadamard_transpose] at hg
    rw [hsq, smul_smul, inv_mul_cancel₀ hNpos, one_smul]
  have hsurj : Function.Surjective (hadamard k).mulVecLin := by
    intro y
    refine ⟨Matrix.mulVec ((((2 ^ k : ℕ) : ℝ)⁻¹) • hadamard k) y, ?_⟩
    change Matrix.mulVec (hadamard k) (Matrix.mulVec ((((2 ^ k : ℕ) : ℝ)⁻¹) • hadamard k) y) = y
    rw [Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
  unfold Matrix.rank
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, card_bool_fun]

private lemma ip2_det_bound (k M : ℕ) (p : ℝ) (hp : 1 / 2 ≤ p)
    (msg : (Fin k → Bool) → Fin M) (out : Fin M → (Fin k → Bool) → ℝ)
    (hout_pm : ∀ m y, out m y = 1 ∨ out m y = -1)
    (hsucc : p * (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
      ((Finset.univ.filter (fun z : (Fin k → Bool) × (Fin k → Bool) =>
        out (msg z.1) z.2 = hadamard k z.1 z.2)).card : ℝ)) :
    (2 * p - 1) ^ 2 * ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ) := by
  let q : (Fin k → Bool) → Fin M → ℝ := fun x m => if msg x = m then 1 else 0
  have hq_nn : ∀ x m, 0 ≤ q x m := fun x m => by by_cases h : msg x = m <;> simp [q, h]
  have hq_sum : ∀ x, ∑ m : Fin M, q x m = 1 := fun x => by simp [q]
  have hout_bd : ∀ m y, |out m y| ≤ 1 := fun m y => by
    rcases hout_pm m y with h | h <;> rw [h] <;> norm_num
  let goodSet : Finset ((Fin k → Bool) × (Fin k → Bool)) :=
    Finset.univ.filter (fun z => out (msg z.1) z.2 = hadamard k z.1 z.2)
  have hprod_pm : ∀ z : (Fin k → Bool) × (Fin k → Bool),
      hadamard k z.1 z.2 * out (msg z.1) z.2 = if z ∈ goodSet then (1 : ℝ) else -1 := by
    intro z
    have hH_pm : hadamard k z.1 z.2 = 1 ∨ hadamard k z.1 z.2 = -1 := by
      simp only [hadamard, Matrix.of_apply]
      exact neg_one_pow_eq_or ℝ (ip2 z.1 z.2)
    by_cases hmem : z ∈ goodSet
    · have heq : out (msg z.1) z.2 = hadamard k z.1 z.2 := (Finset.mem_filter.mp hmem).2
      rw [if_pos hmem, heq]
      rcases hH_pm with h | h <;> rw [h] <;> norm_num
    · have hne : out (msg z.1) z.2 ≠ hadamard k z.1 z.2 :=
        fun h => hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [if_neg hmem]
      rcases hH_pm with h1 | h1 <;> rcases hout_pm (msg z.1) z.2 with h2 | h2
      · exact absurd (h2.trans h1.symm) hne
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
      · exact absurd (h2.trans h1.symm) hne
  have hsum_eq : ∑ x : Fin k → Bool, ∑ y : Fin k → Bool,
      hadamard k x y * (∑ m : Fin M, q x m * out m y) =
      2 * (goodSet.card : ℝ) - (((2 ^ k : ℕ) : ℝ) ^ 2) := by
    calc
      ∑ x, ∑ y, hadamard k x y * (∑ m, q x m * out m y)
          = ∑ x, ∑ y, hadamard k x y * out (msg x) y := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            simp [q]
      _ = ∑ z : (Fin k → Bool) × (Fin k → Bool), hadamard k z.1 z.2 * out (msg z.1) z.2 :=
            (Fintype.sum_prod_type (fun z : (Fin k → Bool) × (Fin k → Bool) =>
              hadamard k z.1 z.2 * out (msg z.1) z.2)).symm
      _ = ∑ z : (Fin k → Bool) × (Fin k → Bool), if z ∈ goodSet then (1 : ℝ) else -1 :=
            Finset.sum_congr rfl fun z _ => hprod_pm z
      _ = ∑ z ∈ goodSet, (1 : ℝ) + ∑ z ∈ goodSetᶜ, (-1 : ℝ) := by
            rw [← Finset.sum_add_sum_compl goodSet]
            congr 1
            · refine Finset.sum_congr rfl fun z hz => by simp [hz]
            · refine Finset.sum_congr rfl fun z hz => by simp [Finset.mem_compl.mp hz]
      _ = (goodSet.card : ℝ) - ((goodSetᶜ).card : ℝ) := by simp [sub_eq_add_neg]
      _ = 2 * (goodSet.card : ℝ) - (((2 ^ k : ℕ) : ℝ) ^ 2) := by
            have hcomp : goodSet.card + goodSetᶜ.card = (2 ^ k) * (2 ^ k) := by
              have hcard := Finset.card_add_card_compl goodSet
              rw [Fintype.card_prod, card_bool_fun] at hcard
              exact hcard
            have hcomp_r : (goodSet.card : ℝ) + (goodSetᶜ.card : ℝ) = ((2 ^ k : ℕ) : ℝ) ^ 2 := by
              have hcast := congrArg (fun n : ℕ => (n : ℝ)) hcomp
              simp only [Nat.cast_add, Nat.cast_mul, ← sq] at hcast
              exact hcast
            linarith
  have hcorr : (2 * p - 1) * (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
      ∑ x, ∑ y, hadamard k x y * (∑ m, q x m * out m y) := by
    rw [hsum_eq]; linarith
  exact one_way_stochastic_ip2_bound k M p hp q out hq_nn hq_sum hout_bd hcorr

private lemma ip2_bilinear_bound (k r : ℕ) (A B p : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 1 / 2 ≤ p)
    (a b : (Fin k → Bool) → Fin r → ℝ)
    (ha : ∀ x, ∑ j, (a x j) ^ 2 ≤ A ^ 2)
    (hb : ∀ y, ∑ j, (b y j) ^ 2 ≤ B ^ 2)
    (hcorr : (2 * p - 1) * (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
      ∑ x, ∑ y, hadamard k x y * (∑ j, a x j * b y j)) :
    (2 * p - 1) * Real.sqrt ((2 ^ k : ℕ) : ℝ) ≤ A * B := by
  set N : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hNpos : 0 < N := by positivity
  have hswap : ∑ x : Fin k → Bool, ∑ y : Fin k → Bool,
      hadamard k x y * (∑ j : Fin r, a x j * b y j) =
      ∑ j : Fin r, ∑ x : Fin k → Bool, ∑ y : Fin k → Bool, a x j * hadamard k x y * b y j := by
    calc ∑ x, ∑ y, hadamard k x y * (∑ j, a x j * b y j)
        = ∑ x, ∑ y, ∑ j, a x j * hadamard k x y * b y j := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ x, ∑ j, ∑ y, a x j * hadamard k x y * b y j :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ j, ∑ x, ∑ y, a x j * hadamard k x y * b y j := Finset.sum_comm
  let t : Fin r → ℝ := fun j => ∑ x, ∑ y, a x j * hadamard k x y * b y j
  let sA : Fin r → ℝ := fun j => Real.sqrt (∑ x, (a x j) ^ 2)
  let sB : Fin r → ℝ := fun j => Real.sqrt (∑ y, (b y j) ^ 2)
  have ht_le : ∀ j : Fin r, t j ≤ Real.sqrt N * sA j * sB j := by
    intro j
    have hL := hadamard_lindsey k (fun x => a x j) (fun y => b y j)
    have hsq : (Real.sqrt N * sA j * sB j) ^ 2 = N * (∑ x, (a x j) ^ 2) * (∑ y, (b y j) ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hNpos.le,
        Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun y _ => sq_nonneg _)]
    have hrhs_nn : 0 ≤ Real.sqrt N * sA j * sB j := by positivity
    nlinarith
  have hsum_t : ∑ j : Fin r, t j ≤
      Real.sqrt N * Real.sqrt (∑ j, ∑ x, (a x j) ^ 2) * Real.sqrt (∑ j, ∑ y, (b y j) ^ 2) := by
    have h1 : ∑ j : Fin r, t j ≤ Real.sqrt N * ∑ j : Fin r, sA j * sB j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => by linarith [ht_le j]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ sA sB
    have hsA_sq : ∑ j : Fin r, (sA j) ^ 2 = ∑ j : Fin r, ∑ x, (a x j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)
    have hsB_sq : ∑ j : Fin r, (sB j) ^ 2 = ∑ j : Fin r, ∑ y, (b y j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (Finset.sum_nonneg fun y _ => sq_nonneg _)
    rw [hsA_sq, hsB_sq] at hcs
    have h2 : ∑ j : Fin r, sA j * sB j ≤
        Real.sqrt (∑ j, ∑ x, (a x j) ^ 2) * Real.sqrt (∑ j, ∑ y, (b y j) ^ 2) := by
      have hsq : (Real.sqrt (∑ j, ∑ x, (a x j) ^ 2) * Real.sqrt (∑ j, ∑ y, (b y j) ^ 2)) ^ 2 =
          (∑ j, ∑ x, (a x j) ^ 2) * (∑ j, ∑ y, (b y j) ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun x _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun y _ => sq_nonneg _)]
      have hnn : 0 ≤ Real.sqrt (∑ j, ∑ x, (a x j) ^ 2) * Real.sqrt (∑ j, ∑ y, (b y j) ^ 2) := by positivity
      nlinarith
    calc ∑ j : Fin r, t j
        ≤ Real.sqrt N * ∑ j : Fin r, sA j * sB j := h1
      _ ≤ Real.sqrt N * (Real.sqrt (∑ j, ∑ x, (a x j) ^ 2) * Real.sqrt (∑ j, ∑ y, (b y j) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = Real.sqrt N * Real.sqrt (∑ j, ∑ x, (a x j) ^ 2) * Real.sqrt (∑ j, ∑ y, (b y j) ^ 2) := by ring
  have hA_tot : ∑ j : Fin r, ∑ x : Fin k → Bool, (a x j) ^ 2 ≤ N * A ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ x : Fin k → Bool, ∑ j : Fin r, (a x j) ^ 2
        ≤ ∑ _x : Fin k → Bool, A ^ 2 := Finset.sum_le_sum fun x _ => ha x
      _ = N * A ^ 2 := by simp [N]
  have hB_tot : ∑ j : Fin r, ∑ y : Fin k → Bool, (b y j) ^ 2 ≤ N * B ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ y : Fin k → Bool, ∑ j : Fin r, (b y j) ^ 2
        ≤ ∑ _y : Fin k → Bool, B ^ 2 := Finset.sum_le_sum fun y _ => hb y
      _ = N * B ^ 2 := by simp [N]
  have hsqrtA : Real.sqrt (∑ j, ∑ x, (a x j) ^ 2) ≤ Real.sqrt N * A := by
    calc Real.sqrt (∑ j, ∑ x, (a x j) ^ 2)
        ≤ Real.sqrt (N * A ^ 2) := Real.sqrt_le_sqrt hA_tot
      _ = Real.sqrt N * Real.sqrt (A ^ 2) := Real.sqrt_mul hNpos.le _
      _ = Real.sqrt N * A := by rw [Real.sqrt_sq hA]
  have hsqrtB : Real.sqrt (∑ j, ∑ y, (b y j) ^ 2) ≤ Real.sqrt N * B := by
    calc Real.sqrt (∑ j, ∑ y, (b y j) ^ 2)
        ≤ Real.sqrt (N * B ^ 2) := Real.sqrt_le_sqrt hB_tot
      _ = Real.sqrt N * Real.sqrt (B ^ 2) := Real.sqrt_mul hNpos.le _
      _ = Real.sqrt N * B := by rw [Real.sqrt_sq hB]
  have hbound : (2 * p - 1) * N ^ 2 ≤ Real.sqrt N * N * (A * B) := by
    rw [hswap] at hcorr
    have hprod : Real.sqrt (∑ j, ∑ x, (a x j) ^ 2) * Real.sqrt (∑ j, ∑ y, (b y j) ^ 2) ≤
        (Real.sqrt N * A) * (Real.sqrt N * B) :=
      mul_le_mul hsqrtA hsqrtB (Real.sqrt_nonneg _) (by positivity)
    calc (2 * p - 1) * N ^ 2
        ≤ ∑ j : Fin r, t j := hcorr
      _ ≤ Real.sqrt N * (Real.sqrt (∑ j, ∑ x, (a x j) ^ 2) * Real.sqrt (∑ j, ∑ y, (b y j) ^ 2)) := by
          linarith [hsum_t]
      _ ≤ Real.sqrt N * ((Real.sqrt N * A) * (Real.sqrt N * B)) :=
          mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _)
      _ = Real.sqrt N * (Real.sqrt N * Real.sqrt N) * (A * B) := by ring
      _ = Real.sqrt N * N * (A * B) := by rw [Real.mul_self_sqrt hNpos.le]
  have hlhs_nn : 0 ≤ (2 * p - 1) * Real.sqrt N := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hAB_nn : 0 ≤ A * B := mul_nonneg hA hB
  have hsq_eq : (Real.sqrt N * N * (A * B)) ^ 2 = N ^ 3 * (A * B) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hNpos.le]; ring
  have hsq_lhs : ((2 * p - 1) * N ^ 2) ^ 2 = N ^ 3 * ((2 * p - 1) * Real.sqrt N) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hNpos.le]; ring
  have hN3_pos : 0 < N ^ 3 := pow_pos hNpos 3
  have hstep : ((2 * p - 1) * N ^ 2) ^ 2 ≤ (Real.sqrt N * N * (A * B)) ^ 2 := by
    have h0 : 0 ≤ (2 * p - 1) * N ^ 2 := mul_nonneg (by linarith) (sq_nonneg N)
    exact pow_le_pow_left₀ h0 hbound 2
  rw [hsq_lhs, hsq_eq] at hstep
  have hfin_sq : ((2 * p - 1) * Real.sqrt N) ^ 2 ≤ (A * B) ^ 2 :=
    le_of_mul_le_mul_left hstep hN3_pos
  nlinarith [sq_nonneg (A * B - (2 * p - 1) * Real.sqrt N)]

theorem associative_recall_and_ip2_lindsey_lower_bound (k : ℕ) :
    (∀ (M : ℕ) (enc : (Fin k → Bool) → Fin M) (dec : Fin M → Fin k → Bool),
      (kvExactRecallGood enc dec).card ≤ M ∧
      ((kvExactRecallGood enc dec).card : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ) / ((2 ^ k : ℕ) : ℝ) ∧
      ((∀ v : Fin k → Bool, dec (enc v) = v) → 2 ^ k ≤ M)) ∧
    (∀ (hk : 2 ≤ k) (δ : ℝ), 0 < δ → δ < 1 →
      ∀ β : ℝ, Real.log ((((k : ℝ) - 1) * (1 - δ)) / δ) ≤ β →
        1 - δ ≤ softmaxMatchWeight k β) ∧
    (∀ (hk : 1 ≤ k), 2 / 3 ≤ softmaxMatchWeight k (Real.log (2 * (k : ℝ)))) ∧
    ((hadamard k).transpose = hadamard k ∧
     (hadamard k).transpose * hadamard k = ((2 ^ k : ℕ) : ℝ) • 1 ∧
     (hadamard k).rank = 2 ^ k ∧
     ∀ (u v : (Fin k → Bool) → ℝ),
       (∑ x, ∑ y, u x * hadamard k x y * v y) ^ 2 ≤
         ((2 ^ k : ℕ) : ℝ) * (∑ x, u x ^ 2) * (∑ y, v y ^ 2)) ∧
    (∀ (M R : ℕ) (p : ℝ), 1 / 2 ≤ p →
      ∀ (μ : Fin R → ℝ)
        (q : Fin R → (Fin k → Bool) → Fin M → ℝ)
        (out : Fin R → Fin M → (Fin k → Bool) → ℝ),
        (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
        (∀ r x m, 0 ≤ q r x m) → (∀ r x, ∑ m, q r x m = 1) →
        (∀ r m y, |out r m y| ≤ 1) →
        (2 * p - 1) * (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
          ∑ r, μ r * (∑ x, ∑ y, hadamard k x y * (∑ m, q r x m * out r m y)) →
        (2 * p - 1) ^ 2 * ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ)) ∧
    (∀ (M : ℕ) (p : ℝ), 1 / 2 ≤ p →
      ∀ (msg : (Fin k → Bool) → Fin M) (out : Fin M → (Fin k → Bool) → ℝ),
        (∀ m y, out m y = 1 ∨ out m y = -1) →
        p * (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
          ((Finset.univ.filter (fun z : (Fin k → Bool) × (Fin k → Bool) =>
            out (msg z.1) z.2 = hadamard k z.1 z.2)).card : ℝ) →
        (2 * p - 1) ^ 2 * ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ)) ∧
    (∀ (r : ℕ) (A B p : ℝ), 0 ≤ A → 0 ≤ B → 1 / 2 ≤ p →
      ∀ (a b : (Fin k → Bool) → Fin r → ℝ),
        (∀ x, ∑ j, (a x j) ^ 2 ≤ A ^ 2) →
        (∀ y, ∑ j, (b y j) ^ 2 ≤ B ^ 2) →
        (2 * p - 1) * (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
          ∑ x, ∑ y, hadamard k x y * (∑ j, a x j * b y j) →
        (2 * p - 1) * Real.sqrt ((2 ^ k : ℕ) : ℝ) ≤ A * B) := by
  refine ⟨?_, ?_, ?_, ⟨hadamard_transpose k, hadamard_gram k, hadamard_rank k, hadamard_lindsey k⟩,
    ?_, fun M p hp msg out hout hsucc => ip2_det_bound k M p hp msg out hout hsucc,
    fun r A B p hA hB hp a b ha hb hcorr => ip2_bilinear_bound k r A B p hA hB hp a b ha hb hcorr⟩
  · intro M enc dec
    have hinj : Set.InjOn enc (kvExactRecallGood enc dec : Set (Fin k → Bool)) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have h1 : dec (enc v₁) = v₁ := (Finset.mem_filter.mp hv₁).2
      have h2 : dec (enc v₂) = v₂ := (Finset.mem_filter.mp hv₂).2
      rw [← h1, heq, h2]
    have hcard_le : (kvExactRecallGood enc dec).card ≤ M := by
      calc (kvExactRecallGood enc dec).card
          ≤ (Finset.univ : Finset (Fin M)).card :=
            Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
        _ = M := by simp
    refine ⟨hcard_le, ?_, ?_⟩
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
    · intro hall
      have hgood : kvExactRecallGood enc dec = Finset.univ := by
        ext v; simp [kvExactRecallGood, hall v]
      rw [hgood, Finset.card_univ, card_bool_fun] at hcard_le
      exact hcard_le
  · intro hk δ hδ0 hδ1 β hβ
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have harg_pos : 0 < (((k : ℝ) - 1) * (1 - δ)) / δ :=
      div_pos (mul_pos hk1 (by linarith)) hδ0
    have hexp_ge : (((k : ℝ) - 1) * (1 - δ)) / δ ≤ Real.exp β := by
      calc (((k : ℝ) - 1) * (1 - δ)) / δ
          = Real.exp (Real.log ((((k : ℝ) - 1) * (1 - δ)) / δ)) := (Real.exp_log harg_pos).symm
        _ ≤ Real.exp β := Real.exp_le_exp.mpr hβ
    have hmul : ((k : ℝ) - 1) * (1 - δ) ≤ δ * Real.exp β := by
      have := (div_le_iff₀ hδ0).mp hexp_ge
      linarith
    have hden_pos : 0 < Real.exp β + ((k : ℝ) - 1) := by linarith [Real.exp_pos β]
    rw [softmaxMatchWeight, le_div_iff₀ hden_pos]
    linarith
  · intro hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by linarith
    rw [softmaxMatchWeight, Real.exp_log h2k_pos]
    have hden_pos : 0 < 2 * (k : ℝ) + ((k : ℝ) - 1) := by linarith
    rw [le_div_iff₀ hden_pos]
    linarith
  · intro M R p hp μ q out hμ_nn hμ_sum hq_nn hq_sum hout_bd havg
    have hex : ∃ r₀ : Fin R, (2 * p - 1) * (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
        ∑ x, ∑ y, hadamard k x y * (∑ m, q r₀ x m * out r₀ m y) := by
      by_contra hno
      push_neg at hno
      have hRpos : ∃ r₁ : Fin R, 0 < μ r₁ := by
        by_contra h0
        push_neg at h0
        have : ∑ r : Fin R, μ r = 0 := Finset.sum_eq_zero fun r _ => le_antisymm (h0 r) (hμ_nn r)
        linarith
      obtain ⟨r₁, hr₁⟩ := hRpos
      have hlt : ∑ r : Fin R, μ r * (∑ x, ∑ y, hadamard k x y * (∑ m, q r x m * out r m y)) <
          ∑ r : Fin R, μ r * ((2 * p - 1) * (((2 ^ k : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_lt_sum (fun r _ => mul_le_mul_of_nonneg_left (hno r).le (hμ_nn r))
          ⟨r₁, Finset.mem_univ r₁, mul_lt_mul_of_pos_left (hno r₁) hr₁⟩
      rw [← Finset.sum_mul, hμ_sum, one_mul] at hlt
      linarith
    obtain ⟨r₀, hr₀⟩ := hex
    exact one_way_stochastic_ip2_bound k M p hp (q r₀) (out r₀) (hq_nn r₀) (hq_sum r₀)
      (hout_bd r₀) hr₀

/-! ### Section 3: Telgarsky ReLU Sawtooth Depth–Width Separation -/

/-- Width-3 ReLU tent function mapping `[0, 1]` onto `[0, 1]` (zero outside `[0, 1]`). -/
def tent (x : ℝ) : ℝ :=
  2 * relu x - 4 * relu (x - 1 / 2) + 2 * relu (x - 1)

/-- Depth-`L` width-`3` ReLU sawtooth composition (`3L` total ReLU neurons). -/
def sawtooth (L : ℕ) (x : ℝ) : ℝ := tent^[L] x

/-- Arbitrary 1-hidden-layer width-`K` ReLU network `c + ∑ j, a_j ReLU(w_j x + b_j)`. -/
def shallowReLU {K : ℕ} (a w b : Fin K → ℝ) (c : ℝ) (x : ℝ) : ℝ :=
  c + ∑ j : Fin K, a j * relu (w j * x + b j)

private lemma tent_eq_first_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    tent x = 2 * x := by
  unfold tent relu
  rw [max_eq_right h0, max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

private lemma tent_eq_second_half {x : ℝ} (h0 : 1 / 2 ≤ x) (h1 : x ≤ 1) :
    tent x = 2 - 2 * x := by
  unfold tent relu
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
  ring

private lemma tent_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    tent x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases le_or_gt x (1 / 2) with h | h
  · rw [tent_eq_first_half hx.1 h]
    exact ⟨by linarith [hx.1], by linarith⟩
  · rw [tent_eq_second_half h.le hx.2]
    exact ⟨by linarith [hx.2], by linarith⟩

private lemma sawtooth_mem_Icc :
    ∀ (L : ℕ) {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → sawtooth L x ∈ Set.Icc (0 : ℝ) 1
  | 0, _, hx => hx
  | L + 1, x, hx => by
    rw [sawtooth, Function.iterate_succ_apply]
    exact sawtooth_mem_Icc L (tent_mem_Icc hx)

private lemma sawtooth_dyadic :
    ∀ (L m : ℕ), m ≤ 2 ^ L →
      sawtooth L ((m : ℝ) / ((2 ^ L : ℕ) : ℝ)) = if Even m then 0 else 1
  | 0, m, hm => by
    simp only [sawtooth, Function.iterate_zero, id_eq, pow_zero, Nat.cast_one, div_one]
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> norm_num
  | L + 1, m, hm => by
    rw [sawtooth, Function.iterate_succ_apply]
    have hpow_pos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
    have hpow_succ : ((2 ^ (L + 1) : ℕ) : ℝ) = 2 * ((2 ^ L : ℕ) : ℝ) := by
      push_cast [pow_succ']
      ring
    by_cases hhalf : m ≤ 2 ^ L
    · have hx0 : 0 ≤ (m : ℝ) / ((2 ^ (L + 1) : ℕ) : ℝ) := by positivity
      have hx1 : (m : ℝ) / ((2 ^ (L + 1) : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [hpow_succ, div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (m : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hhalf
        linarith
      rw [tent_eq_first_half hx0 hx1]
      have harg : 2 * ((m : ℝ) / ((2 ^ (L + 1) : ℕ) : ℝ)) = (m : ℝ) / ((2 ^ L : ℕ) : ℝ) := by
        rw [hpow_succ]; field_simp
      rw [harg]
      exact sawtooth_dyadic L m hhalf
    · have hx0 : 1 / 2 ≤ (m : ℝ) / ((2 ^ (L + 1) : ℕ) : ℝ) := by
        rw [hpow_succ, div_le_div_iff₀ (by norm_num) (by positivity)]
        have : ((2 ^ L : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ^ L ≤ m)
        linarith
      have hx1 : (m : ℝ) / ((2 ^ (L + 1) : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast hm
      rw [tent_eq_second_half hx0 hx1]
      set m' : ℕ := 2 ^ (L + 1) - m
      have hm'_le : m' ≤ 2 ^ L := by
        have hmul : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ']
        omega
      have hm'_cast : (m' : ℝ) = ((2 ^ (L + 1) : ℕ) : ℝ) - (m : ℝ) := by
        rw [show m' = 2 ^ (L + 1) - m from rfl, Nat.cast_sub hm]
      have harg : 2 - 2 * ((m : ℝ) / ((2 ^ (L + 1) : ℕ) : ℝ)) = (m' : ℝ) / ((2 ^ L : ℕ) : ℝ) := by
        rw [hm'_cast, hpow_succ]; field_simp
      rw [harg, ← sawtooth, sawtooth_dyadic L m' hm'_le]
      have heven_iff : Even m' ↔ Even m := by
        rw [Nat.even_sub hm]
        simp [pow_succ']
      simp [heven_iff]

private lemma relu_midpoint_of_no_kink (w b x₀ x₂ : ℝ) (hle : x₀ ≤ x₂)
    (hnokink : ∀ x : ℝ, x₀ < x → x < x₂ → w * x + b ≠ 0) :
    relu (w * ((x₀ + x₂) / 2) + b) = (relu (w * x₀ + b) + relu (w * x₂ + b)) / 2 := by
  by_cases hw : w = 0
  · subst hw; simp [relu]
  · let r : ℝ := -b / w
    have hr_zero : w * r + b = 0 := by simp [r]; field_simp; ring
    have hr_out : r ≤ x₀ ∨ x₂ ≤ r := by
      by_contra h
      push_neg at h
      exact hnokink r h.1 h.2 hr_zero
    unfold relu
    rcases lt_or_gt_of_ne hw with hw_neg | hw_pos
    · rcases hr_out with hleft | hright
      · have h0 : w * x₀ + b ≤ 0 := by
          have : w * x₀ ≤ w * r := mul_le_mul_of_nonpos_left hleft hw_neg.le
          linarith
        have h2 : w * x₂ + b ≤ 0 := by
          have : w * x₂ ≤ w * r := mul_le_mul_of_nonpos_left (le_trans hleft hle) hw_neg.le
          linarith
        have h1 : w * ((x₀ + x₂) / 2) + b ≤ 0 := by linarith
        rw [max_eq_left h1, max_eq_left h0, max_eq_left h2]; ring
      · have h0 : 0 ≤ w * x₀ + b := by
          have : w * r ≤ w * x₀ := mul_le_mul_of_nonpos_left (le_trans hle hright) hw_neg.le
          linarith
        have h2 : 0 ≤ w * x₂ + b := by
          have : w * r ≤ w * x₂ := mul_le_mul_of_nonpos_left hright hw_neg.le
          linarith
        have h1 : 0 ≤ w * ((x₀ + x₂) / 2) + b := by linarith
        rw [max_eq_right h1, max_eq_right h0, max_eq_right h2]; ring
    · rcases hr_out with hleft | hright
      · have h0 : 0 ≤ w * x₀ + b := by
          have : w * r ≤ w * x₀ := mul_le_mul_of_nonneg_left hleft hw_pos.le
          linarith
        have h2 : 0 ≤ w * x₂ + b := by
          have : w * r ≤ w * x₂ := mul_le_mul_of_nonneg_left (le_trans hleft hle) hw_pos.le
          linarith
        have h1 : 0 ≤ w * ((x₀ + x₂) / 2) + b := by linarith
        rw [max_eq_right h1, max_eq_right h0, max_eq_right h2]; ring
      · have h0 : w * x₀ + b ≤ 0 := by
          have : w * x₀ ≤ w * r := mul_le_mul_of_nonneg_left (le_trans hle hright) hw_pos.le
          linarith
        have h2 : w * x₂ + b ≤ 0 := by
          have : w * x₂ ≤ w * r := mul_le_mul_of_nonneg_left hright hw_pos.le
          linarith
        have h1 : w * ((x₀ + x₂) / 2) + b ≤ 0 := by linarith
        rw [max_eq_left h1, max_eq_left h0, max_eq_left h2]; ring

/-- **Theorem 3 (Telgarsky ReLU Sawtooth Depth–Width Separation)**:
For every depth `L ≥ 1`:
1. The width-`3`, depth-`L` ReLU network `sawtooth L = tent^[L]` (using `3 * L` neurons) maps
   `[0, 1]` into `[0, 1]` and matches the exact alternating `{0, 1}` targets on all `2^L + 1`
   dyadic grid points `m / 2^L` (`0` for even `m`, `1` for odd `m`).
2. Any 1-hidden-layer width-`K` ReLU network with `K < 2^(L - 1)` fails to approximate `sawtooth L`
   with uniform error `< 1/2`: there exists a dyadic grid point `m / 2^L ∈ [0, 1]` (`m ≤ 2^L`) with
   `|shallowReLU a w b c (m / 2^L) - sawtooth L (m / 2^L)| ≥ 1/2`. -/
theorem telgarsky_relu_sawtooth_depth_width_separation (L : ℕ) (hL : 1 ≤ L) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, sawtooth L x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ m : ℕ, m ≤ 2 ^ L → sawtooth L ((m : ℝ) / ((2 ^ L : ℕ) : ℝ)) = if Even m then 0 else 1) ∧
    (∀ (K : ℕ), K < 2 ^ (L - 1) →
      ∀ (a w b : Fin K → ℝ) (c : ℝ),
        ∃ m : ℕ, m ≤ 2 ^ L ∧
          (m : ℝ) / ((2 ^ L : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
          (1 / 2 : ℝ) ≤ |shallowReLU a w b c ((m : ℝ) / ((2 ^ L : ℕ) : ℝ)) -
            sawtooth L ((m : ℝ) / ((2 ^ L : ℕ) : ℝ))|) := by
  refine ⟨fun _ hx => sawtooth_mem_Icc L hx, sawtooth_dyadic L, ?_⟩
  intro K hK a w b c
  set N : ℝ := ((2 ^ L : ℕ) : ℝ)
  have hNpos : 0 < N := by positivity
  let kink : Fin K → ℝ := fun j => if w j = 0 then -1 else -b j / w j
  have hfree : ∃ i : Fin (2 ^ (L - 1)),
      ∀ j : Fin K, ¬((2 * (i.val : ℝ)) / N < kink j ∧ kink j < (2 * (i.val : ℝ) + 2) / N) := by
    by_contra hall
    push_neg at hall
    let g : Fin (2 ^ (L - 1)) → Fin K := fun i => Classical.choose (hall i)
    have hg : ∀ i : Fin (2 ^ (L - 1)),
        (2 * (i.val : ℝ)) / N < kink (g i) ∧ kink (g i) < (2 * (i.val : ℝ) + 2) / N :=
      fun i => Classical.choose_spec (hall i)
    have hcard : Fintype.card (Fin K) < Fintype.card (Fin (2 ^ (L - 1))) := by simp [hK]
    obtain ⟨i₁, i₂, hne, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
    have h1 := hg i₁
    have h2 := hg i₂
    rw [hgeq] at h1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hsep : (2 * (i₁.val : ℝ) + 2) / N ≤ (2 * (i₂.val : ℝ)) / N := by
        apply div_le_div_of_nonneg_right _ hNpos.le
        have : i₁.val + 1 ≤ i₂.val := hlt
        have : (i₁.val : ℝ) + 1 ≤ (i₂.val : ℝ) := by exact_mod_cast this
        linarith
      linarith [h1.2, h2.1]
    · have hsep : (2 * (i₂.val : ℝ) + 2) / N ≤ (2 * (i₁.val : ℝ)) / N := by
        apply div_le_div_of_nonneg_right _ hNpos.le
        have : i₂.val + 1 ≤ i₁.val := hgt
        have : (i₂.val : ℝ) + 1 ≤ (i₁.val : ℝ) := by exact_mod_cast this
        linarith
      linarith [h2.2, h1.1]
  obtain ⟨i, hi⟩ := hfree
  have h2pow : 2 * 2 ^ (L - 1) = 2 ^ L := by
    obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    simp [pow_succ']
  have hm0_le : 2 * i.val ≤ 2 ^ L := by omega
  have hm1_le : 2 * i.val + 1 ≤ 2 ^ L := by omega
  have hm2_le : 2 * i.val + 2 ≤ 2 ^ L := by omega
  set x₀ : ℝ := ((2 * i.val : ℕ) : ℝ) / N
  set x₁ : ℝ := ((2 * i.val + 1 : ℕ) : ℝ) / N
  set x₂ : ℝ := ((2 * i.val + 2 : ℕ) : ℝ) / N
  have hmid : x₁ = (x₀ + x₂) / 2 := by
    simp only [x₀, x₁, x₂]
    push_cast
    ring
  have hx02 : x₀ ≤ x₂ := by
    apply div_le_div_of_nonneg_right _ hNpos.le
    exact_mod_cast (by omega : 2 * i.val ≤ 2 * i.val + 2)
  have hf_mid : shallowReLU a w b c x₁ = (shallowReLU a w b c x₀ + shallowReLU a w b c x₂) / 2 := by
    rw [hmid]
    unfold shallowReLU
    have hsum_mid : ∑ j : Fin K, a j * relu (w j * ((x₀ + x₂) / 2) + b j) =
        (∑ j : Fin K, a j * relu (w j * x₀ + b j) +
         ∑ j : Fin K, a j * relu (w j * x₂ + b j)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hwj : w j = 0
      · simp [hwj]
      · have hnokink : ∀ x : ℝ, x₀ < x → x < x₂ → w j * x + b j ≠ 0 := by
          intro x hxa hxb hz
          have hx_eq : x = kink j := by
            simp only [kink, hwj, ↓reduceIte]
            have : w j * x = -b j := by linarith
            field_simp [hwj]
            linarith
          have hlo : (2 * (i.val : ℝ)) / N < kink j := by
            rw [← hx_eq]; simpa [x₀, Nat.cast_mul, Nat.cast_ofNat] using hxa
          have hhi : kink j < (2 * (i.val : ℝ) + 2) / N := by
            rw [← hx_eq]; simpa [x₂, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hxb
          exact hi j ⟨hlo, hhi⟩
        rw [relu_midpoint_of_no_kink (w j) (b j) x₀ x₂ hx02 hnokink]
        ring
    rw [hsum_mid]
    ring
  have hs0 : sawtooth L x₀ = 0 := by
    rw [sawtooth_dyadic L (2 * i.val) hm0_le]
    simp
  have hs1 : sawtooth L x₁ = 1 := by
    rw [sawtooth_dyadic L (2 * i.val + 1) hm1_le]
    have hodd : ¬ Even (2 * i.val + 1) := by intro ⟨r, hr⟩; omega
    simp [hodd]
  have hs2 : sawtooth L x₂ = 0 := by
    rw [sawtooth_dyadic L (2 * i.val + 2) hm2_le]
    have hev : Even (2 * i.val + 2) := ⟨i.val + 1, by omega⟩
    simp [hev]
  have hmem_Icc : ∀ m : ℕ, m ≤ 2 ^ L → ((m : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 := fun m hm =>
    ⟨by positivity, (div_le_one hNpos).mpr (by dsimp only [N]; exact_mod_cast hm)⟩
  by_contra hno
  push_neg at hno
  have he0 := hno (2 * i.val) hm0_le (hmem_Icc _ hm0_le)
  have he1 := hno (2 * i.val + 1) hm1_le (hmem_Icc _ hm1_le)
  have he2 := hno (2 * i.val + 2) hm2_le (hmem_Icc _ hm2_le)
  change |shallowReLU a w b c x₀ - sawtooth L x₀| < 1 / 2 at he0
  change |shallowReLU a w b c x₁ - sawtooth L x₁| < 1 / 2 at he1
  change |shallowReLU a w b c x₂ - sawtooth L x₂| < 1 / 2 at he2
  rw [hs0, sub_zero] at he0
  rw [hs1] at he1
  rw [hs2, sub_zero] at he2
  have hb0 := (abs_lt.mp he0).2
  have hb1 := (abs_lt.mp he1).1
  have hb2 := (abs_lt.mp he2).2
  linarith

/-! ### Section 4: Concrete Witnesses (`A42`) -/

/-- **Theorem 4 (Concrete `A42` Expressivity Separation Witnesses)**:
1. `Dyck-1` & `a^n b^n`: `"(())"` accepted by both (`score = 0`); `"()()"` accepted by `Dyck-1`
   (`0`) but rejected by `a^n b^n` (`≥ 1/25`); `")("` rejected by both (`≥ 1/9`); no `Q`-state FSA
   recognizes either.
2. `k = 4` Associative Recall: any `M < 16` bottleneck fails full recall (accuracy `≤ M / 16 < 1`),
   whereas 1-layer softmax attention at `β = 4` achieves matching weight `> 9 / 10`.
3. `k = 3` `IP₂` Hadamard: `H₃ᵀ H₃ = 8 I`, `rank H₃ = 8`, `p = 3/4` randomized 1-way protocol
   requires `M ≥ 2`, and bilinear attention requires `A B ≥ √2`.
4. Telgarsky depth–width separation: `L = 4` (`12` neurons vs `K < 8`) and `L = 10` (`30` neurons
   vs `K < 512`) both force error `≥ 1/2` on any shallow network. -/
theorem expressivity_a42_witness :
    let w1 := [true, true, false, false]
    let w2 := [true, false, true, false]
    let w3 := [false, true]
    (isDyck1 w1 ∧ isAnBn w1 ∧ dyckScore w1 = 0 ∧ anbnScore w1 = 0) ∧
    (isDyck1 w2 ∧ ¬ isAnBn w2 ∧ dyckScore w2 = 0 ∧ (1 / 25 : ℝ) ≤ anbnScore w2) ∧
    (¬ isDyck1 w3 ∧ ¬ isAnBn w3 ∧ (1 / 9 : ℝ) ≤ dyckScore w3 ∧ (1 / 9 : ℝ) ≤ anbnScore w3) ∧
    (∀ (M : ℕ) (enc : (Fin 4 → Bool) → Fin M) (dec : Fin M → Fin 4 → Bool),
      M < 16 → ((kvExactRecallGood enc dec).card : ℝ) / 16 < 1) ∧
    ((9 / 10 : ℝ) < softmaxMatchWeight 4 4) ∧
    ((hadamard 3).transpose * hadamard 3 = (8 : ℝ) • 1 ∧ (hadamard 3).rank = 8 ∧
      (∀ (M R : ℕ) (μ : Fin R → ℝ)
        (q : Fin R → (Fin 3 → Bool) → Fin M → ℝ)
        (out : Fin R → Fin M → (Fin 3 → Bool) → ℝ),
        (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
        (∀ r x m, 0 ≤ q r x m) → (∀ r x, ∑ m, q r x m = 1) →
        (∀ r m y, |out r m y| ≤ 1) →
        (1 / 2 : ℝ) * 64 ≤
          ∑ r, μ r * (∑ x, ∑ y, hadamard 3 x y * (∑ m, q r x m * out r m y)) →
        (2 : ℝ) ≤ (M : ℝ)) ∧
      (∀ (r : ℕ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
        ∀ (a b : (Fin 3 → Bool) → Fin r → ℝ),
        (∀ x, ∑ j, (a x j) ^ 2 ≤ A ^ 2) →
        (∀ y, ∑ j, (b y j) ^ 2 ≤ B ^ 2) →
        (1 / 2 : ℝ) * 64 ≤ ∑ x, ∑ y, hadamard 3 x y * (∑ j, a x j * b y j) →
        Real.sqrt 2 ≤ A * B)) ∧
    (∀ (K : ℕ), K < 8 → ∀ (a w b : Fin K → ℝ) (c : ℝ),
      ∃ m : ℕ, m ≤ 16 ∧ (1 / 2 : ℝ) ≤ |shallowReLU a w b c ((m : ℝ) / 16) - sawtooth 4 ((m : ℝ) / 16)|) ∧
    (∀ (K : ℕ), K < 512 → ∀ (a w b : Fin K → ℝ) (c : ℝ),
      ∃ m : ℕ, m ≤ 1024 ∧ (1 / 2 : ℝ) ≤ |shallowReLU a w b c ((m : ℝ) / 1024) - sawtooth 10 ((m : ℝ) / 1024)|) := by
  have h1 := causal_attention_dyck1_anbn_vs_fsa
  have h2 := associative_recall_and_ip2_lindsey_lower_bound 4
  have h3 := associative_recall_and_ip2_lindsey_lower_bound 3
  have ht4 := telgarsky_relu_sawtooth_depth_width_separation 4 (by norm_num)
  have ht10 := telgarsky_relu_sawtooth_depth_width_separation 10 (by norm_num)
  have hw1_anbn : isAnBn [true, true, false, false] := ⟨2, rfl⟩
  have hw1_dyck : isDyck1 [true, true, false, false] := isDyck1_anbn_pair 2
  have hw2_dyck : isDyck1 [true, false, true, false] := by
    refine ⟨?_, by decide⟩
    intro k hk
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by simp at hk; omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;> decide
  have hw2_not_anbn : ¬ isAnBn [true, false, true, false] := by
    rintro ⟨n, hn⟩
    have hlen := congrArg List.length hn
    simp at hlen
    have hn2 : n = 2 := by omega
    subst hn2
    simp at hn
  have hw3_not_dyck : ¬ isDyck1 [false, true] := by
    rintro ⟨hp, _⟩
    have h := hp 1 (by norm_num)
    simp [listBalInt, tokInt] at h
  have hw3_not_anbn : ¬ isAnBn [false, true] := by
    rintro ⟨n, hn⟩
    have hlen := congrArg List.length hn
    simp at hlen
    have hn1 : n = 1 := by omega
    subst hn1
    simp at hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hw1_dyck, hw1_anbn, (h1.2.1 _).1.mpr hw1_dyck, (h1.2.2.1 _).1.mpr hw1_anbn⟩
  · refine ⟨hw2_dyck, hw2_not_anbn, (h1.2.1 _).1.mpr hw2_dyck, ?_⟩
    have hm := ((h1.2.2.1 [true, false, true, false]).2.2 hw2_not_anbn).2
    norm_num at hm ⊢
    exact hm
  · refine ⟨hw3_not_dyck, hw3_not_anbn, ?_, ?_⟩
    · have hm := ((h1.2.1 [false, true]).2.2 hw3_not_dyck).2
      norm_num at hm ⊢
      exact hm
    · have hm := ((h1.2.2.1 [false, true]).2.2 hw3_not_anbn).2
      norm_num at hm ⊢
      exact hm
  · intro M enc dec hM
    have hacc := (h2.1 M enc dec).2.1
    norm_num at hacc
    have hM_r : (M : ℝ) < 16 := by exact_mod_cast hM
    linarith
  · rw [softmaxMatchWeight]
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he4 : (2.7 : ℝ) ^ 4 < Real.exp 4 := by
      have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    norm_num
    have hden_pos : 0 < Real.exp 4 + 3 := by linarith [Real.exp_pos 4]
    rw [lt_div_iff₀ hden_pos]
    norm_num at he4
    linarith
  · refine ⟨by simpa using h3.2.2.2.1.2.1, by simpa using h3.2.2.2.1.2.2.1, ?_, ?_⟩
    · intro M R μ q out hμ_nn hμ_sum hq_nn hq_sum hout_bd havg
      have hb := h3.2.2.2.2.1 M R (3 / 4) (by norm_num) μ q out hμ_nn hμ_sum hq_nn hq_sum hout_bd
        (by norm_num at havg ⊢; exact havg)
      norm_num at hb
      exact_mod_cast hb
    · intro r A B hA hB a b ha hb hcorr
      have hbil := h3.2.2.2.2.2.2 r A B (3 / 4) hA hB (by norm_num) a b ha hb
        (by norm_num at hcorr ⊢; exact hcorr)
      have hsqrt8 : (1 / 2 : ℝ) * Real.sqrt 8 = Real.sqrt 2 := by
        have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
          have : (8 : ℝ) = 4 * 2 := by norm_num
          rw [this, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        rw [h8]; ring
      norm_num at hbil
      linarith [hbil, hsqrt8]
  · intro K hK a w b c
    obtain ⟨m, hm, _, herr⟩ := ht4.2.2 K (by norm_num; exact hK) a w b c
    exact ⟨m, by norm_num at hm; exact hm, by norm_num at herr; exact herr⟩
  · intro K hK a w b c
    obtain ⟨m, hm, _, herr⟩ := ht10.2.2 K (by norm_num; exact hK) a w b c
    exact ⟨m, by norm_num at hm; exact hm, by norm_num at herr; exact herr⟩

end TheoryLab.NNSubRiemannian.A42
