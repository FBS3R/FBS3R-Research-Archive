import APEX.Transfer.Universal

/-!
# A universal exact law for the low spectral moments of constraint automata

Setting of `APEX.Transfer.Universal`: any finite `Q`, any relation `R` (allowed ordered
nearest-neighbour pairs), any relation `H` (allowed single-site moves), and the open-chain
adjacency matrix `A_n = chainMat R H n`.

For a cyclic single-site trajectory `β : Fin k → Q` call `β` *full* if it changes at every
time step (`flips β = univ`) and every change is an `H`-move (`Ok H β`); for `k = 2` these
are the pairs `a ≠ b` with `H a b ∧ H b a`, for `k = 3` the oriented `H`-triangles.

With `T0` the 0/1 matrix of `R`:
* `Lvec i = 1ᵀ T0^i` (left boundary vector), `Rvec j = T0^j 1` (right boundary vector)
  (`Lvec_eq`, `Rvec_eq`);
* `Lc β 0 = 1`, `Lc β (i+1) = ∑_p [∀t, R p (β t)] (1ᵀ T0^i)_p`
  (the number of legal words of length `i+1` that can sit to the left of a site running `β`);
* `Rc β 0 = 1`, `Rc β (j+1) = ∑_q [∀t, R (β t) q] (T0^j 1)_q` (same, to the right).

**Main theorem** (`trace_low_moment`). For `1 ≤ k ≤ 3` and every `n`,
`Tr (A_{n+1})^k = ∑_{β full} ∑_{i=0}^{n} Lc β i · Rc β (n - i)`.

So for `k = 2, 3` the moment sequences are *exact convolutions of two linear recurrence
sequences driven by `T0`*, summed over the single-site closed move cycles.  The `k = 2` case is
spelled out over pairs in `second_moment`.  Consequences (not formalised here; checked
numerically, see the report): if `T0` is primitive with Perron root `λ` and left/right Perron
vectors `ℓ, r`, then `Tr A_n^2 / dim_n = σ² n + O(1)` with
`σ² = ℓᵀ W r / (λ² ℓᵀ r)`, `W = ∑_{a≠b, H a b, H b a} (T0 e_a ∘ T0 e_b)(e_aᵀ T0 ∘ e_bᵀ T0)`,
and the analogous single-site formula for the third moment.

Proof: the transfer recursion `g` of `UniversalCore` (`chain_trace`).  For `k ≤ 3` a counted
array contains exactly one non-constant trajectory and it is full (every non-constant trajectory
uses at least two time labels, `two_le_card_flips`); the constants to its left are counted by
`1ᵀ T0^i`, those to its right by `T0^j 1`.
-/

namespace APEX.Transfer.UniversalLaw

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset
open APEX.Transfer.Universal
open scoped Matrix

variable {Q : Type*} [Fintype Q] [DecidableEq Q]
variable (R H : Q → Q → Prop) [DecidableRel R] [DecidableRel H]
variable {k : ℕ}

/-! ### Boundary vectors and boundary counts -/

/-- `Lvec i = 1ᵀ T0^i`. -/
def Lvec : ℕ → Q → ℤ
  | 0 => fun _ => 1
  | i + 1 => fun q => ∑ p, (if R p q then Lvec i p else 0)

/-- `Rvec j = T0^j 1`. -/
def Rvec : ℕ → Q → ℤ
  | 0 => fun _ => 1
  | j + 1 => fun p => ∑ q, (if R p q then Rvec j q else 0)

/-- Left boundary count of a trajectory `β`. -/
def Lc (β : Traj Q k) : ℕ → ℤ
  | 0 => 1
  | i + 1 => ∑ p, (if Compat R (cst p) β then Lvec R i p else 0)

/-- Right boundary count of a trajectory `β`. -/
def Rc (β : Traj Q k) : ℕ → ℤ
  | 0 => 1
  | j + 1 => ∑ q, (if Compat R β (cst q) then Rvec R j q else 0)

/-- Full trajectories: a change at every time step, each change an allowed move. -/
def Full (Q : Type*) [Fintype Q] [DecidableEq Q] (H : Q → Q → Prop) [DecidableRel H] (k : ℕ) :
    Finset (Traj Q k) :=
  univ.filter (fun β : Traj Q k => flips β = univ ∧ Ok H β)

theorem Lvec_eq (i : ℕ) : Lvec R i = (fun _ => (1 : ℤ)) ᵥ* (T0 R) ^ i := by
  induction i with
  | zero => funext q; simp [Lvec]
  | succ i ih =>
    funext q
    rw [pow_succ, ← Matrix.vecMul_vecMul, ← ih]
    simp only [Lvec, Matrix.vecMul, dotProduct, T0, Matrix.of_apply]
    refine sum_congr rfl (fun p _ => ?_)
    split_ifs <;> simp

theorem Rvec_eq (j : ℕ) : Rvec R j = (T0 R) ^ j *ᵥ (fun _ => (1 : ℤ)) := by
  induction j with
  | zero => funext q; simp [Rvec]
  | succ j ih =>
    funext p
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    simp only [Rvec, Matrix.mulVec, dotProduct, T0, Matrix.of_apply]
    refine sum_congr rfl (fun q _ => ?_)
    split_ifs <;> simp

/-! ### Evaluating the transfer recursion for `k ≤ 3` -/

lemma g_zero' (w : Traj Q k → ℤ) (β : Traj Q k) (F : Finset (Fin k)) : g R H w 0 β F = 0 := by
  simp [g]

lemma g_succ' (w : Traj Q k → ℤ) (n : ℕ) (β' : Traj Q k) (F' : Finset (Fin k)) :
    g R H w (n + 1) β' F' = if flips β' ⊆ F' ∧ Ok H β' then
      (if n = 0 ∧ F' \ flips β' = ∅ then w β' else 0) +
        ∑ β : Traj Q k, (if Compat R β β' then g R H w n β (F' \ flips β') else 0)
      else 0 := by
  simp [g]

lemma g_not_sub (w : Traj Q k → ℤ) (n : ℕ) (β : Traj Q k) (F : Finset (Fin k))
    (h : ¬ flips β ⊆ F) : g R H w n β F = 0 := by
  cases n with
  | zero => exact g_zero' R H w β F
  | succ n => rw [g_succ', if_neg (fun h' => h h'.1)]

/-- A nonempty set of fewer than two time labels can never be covered. -/
lemma g_small (w : Traj Q k → ℤ) :
    ∀ (n : ℕ) (γ : Traj Q k) (F : Finset (Fin k)), F.Nonempty → F.card < 2 →
      g R H w n γ F = 0 := by
  intro n
  induction n with
  | zero => intro γ F _ _; exact g_zero' R H w γ F
  | succ n ih =>
    intro γ F hF hc
    rw [g_succ']
    by_cases h : flips γ ⊆ F ∧ Ok H γ
    · rw [if_pos h]
      have h0 : flips γ = ∅ := by
        by_contra hne
        have h2 := two_le_card_flips (nonempty_iff_ne_empty.2 hne)
        have := card_le_card h.1
        omega
      rw [h0, sdiff_empty, if_neg (fun h' => (nonempty_iff_ne_empty.1 hF) h'.2), zero_add]
      exact sum_eq_zero (fun β _ => by rw [ih β F hF hc]; simp)
    · rw [if_neg h]

/-- Sums over all trajectories of a function vanishing off the constants. -/
lemma sum_cst_only [NeZero k] (f : Traj Q k → ℤ) (hf : ∀ β, (flips β).Nonempty → f β = 0) :
    ∑ β, f β = ∑ q, f (cst q) := by
  rw [sum_split, add_eq_left]
  exact sum_eq_zero (fun β hβ => hf β (mem_filter.1 hβ).2)

/-- Constant trajectories with no time labels left: `g (i+1) (cst q) ∅ = (1ᵀ T0^i)_q`. -/
lemma g_cst_empty [NeZero k] (i : ℕ) (q : Q) :
    g R H (fun _ => 1) (i + 1) (cst q : Traj Q k) ∅ = Lvec R i q := by
  induction i generalizing q with
  | zero =>
    rw [g_succ', if_pos ⟨by simp [flips_cst], ok_cst H q⟩, if_pos ⟨rfl, by simp [flips_cst]⟩]
    simp [g_zero', Lvec]
  | succ i ih =>
    rw [g_succ', if_pos ⟨by simp [flips_cst], ok_cst H q⟩, if_neg (fun h => by omega),
      zero_add, flips_cst, sdiff_empty]
    rw [sum_cst_only]
    · simp only [compat_cst, ih, Lvec]
    · intro β hβ
      rw [g_not_sub R H _ _ β ∅ (fun h => by
        obtain ⟨t, ht⟩ := hβ; exact absurd (h ht) (by simp))]
      simp

/-- Full trajectories: `g (i+1) β univ = Lc β i`. -/
lemma g_full [NeZero k] (i : ℕ) (β : Traj Q k) (hβ : β ∈ Full Q H k) :
    g R H (fun _ => 1) (i + 1) β univ = Lc R β i := by
  obtain ⟨hfl, hok⟩ := (mem_filter.1 hβ).2
  rw [g_succ', if_pos ⟨by simp [hfl], hok⟩, hfl, sdiff_self, bot_eq_empty]
  cases i with
  | zero => simp [g_zero', Lc]
  | succ i =>
    rw [if_neg (fun h => by omega), zero_add, sum_cst_only]
    · simp only [g_cst_empty, Lc]
    · intro γ hγ
      rw [g_not_sub R H _ _ γ ∅ (fun h => by
        obtain ⟨t, ht⟩ := hγ; exact absurd (h ht) (by simp))]
      simp

/-- For `k ≤ 3`, a non-constant trajectory that is not full contributes nothing. -/
lemma g_nonfull [NeZero k] (hk : k ≤ 3) (n : ℕ) (β : Traj Q k) (hne : (flips β).Nonempty)
    (hnf : β ∉ Full Q H k) : g R H (fun _ => 1) n β univ = 0 := by
  cases n with
  | zero => exact g_zero' R H _ β univ
  | succ n =>
    rw [g_succ']
    by_cases h : flips β ⊆ univ ∧ Ok H β
    · rw [if_pos h]
      have hfu : flips β ≠ univ := fun e => hnf (mem_filter.2 ⟨mem_univ _, e, h.2⟩)
      have hF : (univ \ flips β).Nonempty := by
        rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
        exact fun e => hfu (univ_subset_iff.1 e)
      have h2 := two_le_card_flips hne
      have hc : (univ \ flips β).card < 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        omega
      rw [if_neg (fun h' => (nonempty_iff_ne_empty.1 hF) h'.2), zero_add]
      exact sum_eq_zero (fun γ _ => by rw [g_small R H _ n γ _ hF hc]; simp)
    · rw [if_neg h]

lemma Full_subset_act [NeZero k] : Full Q H k ⊆ act Q k := by
  intro β hβ
  obtain ⟨hfl, -⟩ := (mem_filter.1 hβ).2
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [hfl]
  exact ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩, mem_univ _⟩

/-- For `k ≤ 3`, sums over non-constant trajectories reduce to full ones. -/
lemma sum_act_eq_full [NeZero k] (hk : k ≤ 3) (n : ℕ) (c : Traj Q k → ℤ) :
    ∑ β ∈ act Q k, c β * g R H (fun _ => 1) n β univ =
      ∑ β ∈ Full Q H k, c β * g R H (fun _ => 1) n β univ := by
  symm
  refine sum_subset (Full_subset_act H) (fun β hβ hnf => ?_)
  rw [g_nonfull R H hk n β (mem_filter.1 hβ).2 hnf, mul_zero]

/-- Recursion of the constant trajectories with all time labels still to be covered. -/
lemma g_cst_univ [NeZero k] (hk : k ≤ 3) (n : ℕ) (q : Q) :
    g R H (fun _ => 1) (n + 1) (cst q : Traj Q k) univ =
      ∑ p, (if R p q then g R H (fun _ => 1) n (cst p : Traj Q k) univ else 0) +
        ∑ β ∈ Full Q H k, (if Compat R β (cst q) then 1 else 0) *
          g R H (fun _ => 1) n β univ := by
  have hk0 : (univ : Finset (Fin k)) ≠ ∅ := by
    rw [← nonempty_iff_ne_empty]
    exact ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩, mem_univ _⟩
  rw [g_succ', if_pos ⟨by simp [flips_cst], ok_cst H q⟩, flips_cst, sdiff_empty,
    if_neg (fun h => hk0 h.2), zero_add, sum_split]
  simp only [compat_cst]
  congr 1
  rw [← sum_act_eq_full R H hk n]
  refine sum_congr rfl (fun β _ => ?_)
  split_ifs <;> simp

/-- The convolution identity for the constants, against every right vector `Rvec j`. -/
lemma cst_conv [NeZero k] (hk : k ≤ 3) (n : ℕ) : ∀ j : ℕ,
    ∑ q, g R H (fun _ => 1) (n + 1) (cst q : Traj Q k) univ * Rvec R j q =
      ∑ β ∈ Full Q H k, ∑ i ∈ range n, Lc R β i * Rc R β (n - i + j) := by
  induction n with
  | zero =>
    intro j
    have hk0 : (univ : Finset (Fin k)) ≠ ∅ := by
      rw [← nonempty_iff_ne_empty]
      exact ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩, mem_univ _⟩
    simp [g_succ', flips_cst, ok_cst, g_zero', hk0]
  | succ n ih =>
    intro j
    simp_rw [g_cst_univ R H hk (n + 1)]
    have hfull : ∀ q, ∑ β ∈ Full Q H k, (if Compat R β (cst q) then (1 : ℤ) else 0) *
        g R H (fun _ => 1) (n + 1) β univ =
        ∑ β ∈ Full Q H k, (if Compat R β (cst q) then (1 : ℤ) else 0) * Lc R β n := by
      intro q
      refine sum_congr rfl (fun β hβ => ?_)
      rw [g_full R H n β hβ]
    simp_rw [hfull, add_mul, sum_add_distrib]
    -- the constant part
    have h1 : ∑ q, (∑ p, if R p q then g R H (fun _ => 1) (n + 1) (cst p : Traj Q k) univ
        else 0) * Rvec R j q =
        ∑ p, g R H (fun _ => 1) (n + 1) (cst p : Traj Q k) univ * Rvec R (j + 1) p := by
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl (fun p _ => ?_)
      simp only [Rvec, mul_sum]
      refine sum_congr rfl (fun q _ => ?_)
      split_ifs <;> simp
    -- the full part
    have h2 : ∑ q, (∑ β ∈ Full Q H k, (if Compat R β (cst q) then (1 : ℤ) else 0) *
        Lc R β n) * Rvec R j q = ∑ β ∈ Full Q H k, Lc R β n * Rc R β (j + 1) := by
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl (fun β _ => ?_)
      simp only [Rc, mul_sum]
      refine sum_congr rfl (fun q _ => ?_)
      split_ifs <;> simp
    rw [h1, h2, ih (j + 1), ← sum_add_distrib]
    refine sum_congr rfl (fun β _ => ?_)
    rw [sum_range_succ]
    congr 1
    · refine sum_congr rfl (fun i hi => ?_)
      have := mem_range.1 hi
      congr 2
      omega
    · congr 2
      omega

/-- **Universal low-moment law.** For every finite constraint automaton `(Q, R, H)`, every
`1 ≤ k ≤ 3` and every `n`:
`Tr (chainMat R H (n+1))^k = ∑_{β full} ∑_{i=0}^{n} Lc β i · Rc β (n-i)`. -/
theorem trace_low_moment (hk1 : 1 ≤ k) (hk : k ≤ 3) (n : ℕ) :
    Matrix.trace (chainMat R H (n + 1) ^ k) =
      ∑ β ∈ Full Q H k, ∑ i ∈ range (n + 1), Lc R β i * Rc R β (n - i) := by
  have : NeZero k := ⟨by omega⟩
  rw [chain_trace, sum_split]
  have hact : ∑ β ∈ act Q k, g R H (fun _ => 1) (n + 1) β univ =
      ∑ β ∈ Full Q H k, Lc R β n := by
    have := sum_act_eq_full R H hk (n + 1) (fun _ => 1)
    simp only [one_mul] at this
    rw [this]
    exact sum_congr rfl (fun β hβ => g_full R H n β hβ)
  have hc := cst_conv R H hk n 0
  simp only [Rvec, mul_one, Nat.add_zero] at hc
  rw [hact, hc, ← sum_add_distrib]
  refine sum_congr rfl (fun β _ => ?_)
  rw [sum_range_succ, Nat.sub_self]
  simp [Rc]

/-- The empty chain has zero moments. -/
theorem trace_zero_chain (hk1 : 1 ≤ k) : Matrix.trace (chainMat R H 0 ^ k) = 0 := by
  have : NeZero k := ⟨by omega⟩
  rw [chain_trace]
  simp [g_zero']

/-! ### The second moment over pairs of states -/

/-- The two-step trajectory `a, b`. -/
def pair (a b : Q) : Traj Q 2 := ![a, b]

lemma rot0 : finRotate 2 0 = 1 := by decide
lemma rot1 : finRotate 2 1 = 0 := by decide

lemma flips_pair (a b : Q) : flips (pair a b) = if a = b then ∅ else univ := by
  ext t
  fin_cases t <;> by_cases h : a = b <;>
    simp [mem_flips, pair, h, rot0, rot1, eq_comm]

lemma compat_cst_pair (p a b : Q) : Compat R (cst p) (pair a b) ↔ R p a ∧ R p b := by
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ t; fin_cases t <;> simpa [cst, pair]

lemma compat_pair_cst (q a b : Q) : Compat R (pair a b) (cst q) ↔ R a q ∧ R b q := by
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ t; fin_cases t <;> simpa [cst, pair]

lemma pair_mem_Full (a b : Q) : pair a b ∈ Full Q H 2 ↔ a ≠ b ∧ H a b ∧ H b a := by
  simp only [Full, mem_filter, mem_univ, true_and, flips_pair]
  by_cases h : a = b
  · subst h
    have : (∅ : Finset (Fin 2)) ≠ univ := fun e => by simpa using congrArg (fun s => (0 : Fin 2) ∈ s) e
    simp [this]
  · simp only [h, if_false, ne_eq, not_false_eq_true, true_and]
    constructor
    · intro hok
      refine ⟨?_, ?_⟩
      · have := hok 0 (by simp [pair, rot0, Ne.symm h]); simpa [pair, rot0] using this
      · have := hok 1 (by simp [pair, rot1, h]); simpa [pair, rot1] using this
    · rintro ⟨h1, h2⟩ t _
      fin_cases t <;> simpa [pair, rot0, rot1]

/-- Left boundary count of a move `a ↔ b`: `1ᵀ T0^i` restricted to common left neighbours. -/
lemma Lc_pair (a b : Q) (i : ℕ) :
    Lc R (pair a b) (i + 1) = ∑ p, (if R p a ∧ R p b then Lvec R i p else 0) := by
  simp only [Lc, compat_cst_pair]

/-- Right boundary count of a move `a ↔ b`: `T0^j 1` restricted to common right neighbours. -/
lemma Rc_pair (a b : Q) (j : ℕ) :
    Rc R (pair a b) (j + 1) = ∑ q, (if R a q ∧ R b q then Rvec R j q else 0) := by
  simp only [Rc, compat_pair_cst]

/-- **Exact second-moment law.** For every finite constraint automaton and every `n`,
`Tr (chainMat R H (n+1))^2 = ∑_{a ≠ b, H a b, H b a} ∑_{i=0}^{n} Lc (a,b) i · Rc (a,b) (n-i)`,
with `Lc (a,b) (i+1) = ∑_{p : R p a ∧ R p b} (1ᵀT0^i)_p` and
`Rc (a,b) (j+1) = ∑_{q : R a q ∧ R b q} (T0^j 1)_q` (`Lc_pair`, `Rc_pair`, `Lvec_eq`, `Rvec_eq`). -/
theorem second_moment (n : ℕ) :
    Matrix.trace (chainMat R H (n + 1) ^ 2) =
      ∑ a, ∑ b, (if a ≠ b ∧ H a b ∧ H b a then
        ∑ i ∈ range (n + 1), Lc R (pair a b) i * Rc R (pair a b) (n - i) else 0) := by
  rw [trace_low_moment R H (by norm_num) (by norm_num), Full, sum_filter]
  rw [← (piFinTwoEquiv fun _ => Q).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
  have e : (piFinTwoEquiv fun _ => Q).symm (a, b) = pair a b := by
    funext t; fin_cases t <;> rfl
  rw [e]
  have := pair_mem_Full H a b
  simp only [Full, mem_filter, mem_univ, true_and] at this
  rw [if_congr this rfl rfl]

end APEX.Transfer.UniversalLaw

