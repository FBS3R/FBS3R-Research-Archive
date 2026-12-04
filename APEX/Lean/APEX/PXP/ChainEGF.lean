/-
# The chain count `c_m = chainCount m` via a weighted-path triangle

Setting: `chainCount m` (`APEX.PXP.TopCoefficient`) counts chains of `m` two-flip cyclic
trajectories on `Fin (2m)` with disjoint flip sets covering all times and consecutive
members blockade-compatible; `P_m.coeff (3m-2) = (-1)^(m-1) chainCount m`.

## Proved here (for every `m ≥ 1`)
* `cnt_eq_W`: for `β` with exactly two flips, `flips β ⊆ F`, `|F| = 2(j+1)`:
  `cnt (j+1) β F = W (j+1) (ins β F)`, where `ins β F` is the number of points of `F`
  strictly inside the occupied arc of `β` and `W` is the triangle
  `W 1 p = [p = 0]`,
  `W (j+1) p = ∑_{y < 2j-p-1} (2j-p-1-y) · W j y`   (`j ≥ 1`).
  Key step: `sum_compat` (the compatible predecessors of an arc with `q` free outside points
  and `y` points inside number exactly `q-1-y`).
* `chainCount_eq_two_mul_u`: `chainCount (m+1) = 2(m+1) · u (m+1)`, `u m = ∑_{p ≤ 2m-2} W m p`.
  Equivalently `u_m = ∑_{y_1,…,y_{m-1} ≥ 0} ∏_{k=1}^{m-1} (2k-1-y_{k-1}-y_k)_+` with `y_0 = 0`.
* `chainCount_values`: kernel-checked `chainCount m` for `m = 4,…,12`
  (568, 14560, 546492, …, 374681088289208424).
* `recurrence_upto_15`: kernel check, for `1 ≤ m ≤ 15`, of
  `∑_{j<m} C(2m-1,2j) ε_j 2^{m-1-j} u_{m-j} = ε_{m-1}` (`ε = 1,-1,-1,1,…`, period 4), which is
  the coefficient form of the corrected EGF identity
  `∑_{m≥1} c_m s^{2m}/(2m)! = 2s sinh(s/2)cos(s/2) / (cosh(s/2)cos(s/2) - sinh(s/2)sin(s/2))`.

## Not formalized
The recurrence (equivalently the corrected EGF) for all `m`; the companion file
`ChainEGFLiteral.lean` proves that the conjecture with `s^m/m!` (as literally recorded) is false.
-/
import APEX.PXP.TopCoefficient

namespace APEX.PXP.ChainEGF

open Finset APEX.PXP APEX.PXP.TopCoefficient

set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-! ### The weighted-path triangle -/

/-- `W j p`: weighted number of partial chains of length `j` whose last arc contains `p`
remaining flip points strictly inside. -/
def W : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, p => if p = 0 then 1 else 0
  | j + 2, p => ∑ y ∈ range (2 * (j + 1) - p - 1), (2 * (j + 1) - p - 1 - y) * W (j + 1) y

/-- `u m = ∑_{p ≤ 2m-2} W m p`; we prove `chainCount m = 2m · u m`. -/
def u (m : ℕ) : ℕ := ∑ p ∈ range (2 * m - 1), W m p

/-! ### Two counting lemmas on finite sets of naturals -/

lemma sum_card_filter_gt (S : Finset ℕ) :
    ∀ g : ℕ → ℕ, ∑ x ∈ S, g (S.filter (x < ·)).card = ∑ i ∈ range S.card, g i := by
  induction S using Finset.induction_on_max with
  | empty => intro g; simp
  | insert M S hM ih =>
    intro g
    have hMS : M ∉ S := fun h => lt_irrefl _ (hM M h)
    rw [sum_insert hMS, card_insert_of_notMem hMS, sum_range_succ']
    have h1 : (insert M S).filter (M < ·) = ∅ := by
      ext x; simp only [mem_filter, mem_insert, Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | hx) h
      · exact lt_irrefl _ h
      · exact lt_asymm h (hM x hx)
    have h2 : ∀ x ∈ S, ((insert M S).filter (x < ·)).card = (S.filter (x < ·)).card + 1 := by
      intro x hx
      rw [filter_insert, if_pos (hM x hx), card_insert_of_notMem (by simp [hMS])]
    rw [h1, card_empty, sum_congr rfl (fun x hx => by rw [h2 x hx]), ih (fun i => g (i + 1))]
    exact add_comm _ _

lemma sum_range_tri (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range n, (n - i) * f i = ∑ i ∈ range n, f i + ∑ i ∈ range (n - 1), (n - 1 - i) * f i := by
  rcases n with _ | n
  · simp
  · rw [show n + 1 - 1 = n by omega, sum_range_succ (fun i => (n + 1 - i) * f i) n,
      sum_range_succ (fun i => f i) n, show n + 1 - n = 1 by omega, one_mul]
    have : ∑ x ∈ range n, (n + 1 - x) * f x = ∑ x ∈ range n, f x + ∑ x ∈ range n, (n - x) * f x := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun i hi => ?_)
      have : i < n := mem_range.1 hi
      rw [show n + 1 - i = 1 + (n - i) by omega]; ring
    rw [this]; ring

lemma sum_pairs (S : Finset ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ S, ∑ z ∈ S.filter (x < ·), f (S.filter (fun w => x < w ∧ w < z)).card =
      ∑ i ∈ range (S.card - 1), (S.card - 1 - i) * f i := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert M S hM ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hM M h)
    rw [sum_insert hMS, card_insert_of_notMem hMS, show S.card + 1 - 1 = S.card by omega]
    have h1 : (insert M S).filter (M < ·) = ∅ := by
      ext x; simp only [mem_filter, mem_insert, Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | hx) h
      · exact lt_irrefl _ h
      · exact lt_asymm h (hM x hx)
    rw [h1, sum_empty, zero_add]
    have h2 : ∀ x ∈ S, ∑ z ∈ (insert M S).filter (x < ·),
        f ((insert M S).filter (fun w => x < w ∧ w < z)).card =
        f (S.filter (x < ·)).card +
          ∑ z ∈ S.filter (x < ·), f (S.filter (fun w => x < w ∧ w < z)).card := by
      intro x hx
      rw [filter_insert, if_pos (hM x hx), sum_insert (by simp [hMS])]
      congr 1
      · congr 2
        rw [filter_insert, if_neg (by simp)]
        exact filter_congr (fun w hw => by simp [hM w hw])
      · refine sum_congr rfl (fun z hz => ?_)
        have hz' := (mem_filter.1 hz).1
        rw [filter_insert, if_neg (by have := hM z hz'; omega)]
    rw [sum_congr rfl h2, sum_add_distrib, ih, sum_card_filter_gt S f, sum_range_tri f S.card]

/-! ### Cyclic offsets -/

section Offsets

variable {k : ℕ} [NeZero k]

/-- The offset of `t` after the base point `s` (cyclically, in `0..k-1`). -/
def off (s t : Fin k) : ℕ := (t - s).val

lemma off_lt (s t : Fin k) : off s t < k := (t - s).isLt

lemma off_inj (s : Fin k) {t t' : Fin k} (h : off s t = off s t') : t = t' := by
  have : t - s = t' - s := Fin.ext h
  simpa using this

lemma off_self (s : Fin k) : off s s = 0 := by simp [off]

lemma exists_off (s : Fin k) {i : ℕ} (hi : i < k) : ∃ t, off s t = i :=
  ⟨s + ⟨i, hi⟩, by simp [off]⟩

lemma val_add_one_gen (x : Fin k) :
    ((x + 1 : Fin k) : ℕ) = if (x : ℕ) + 1 < k then (x : ℕ) + 1 else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := NeZero.pos k; omega⟩
  rw [Fin.val_add_one]
  have := x.isLt
  by_cases h : x = Fin.last n
  · rw [if_pos h, if_neg]; rw [h]; simp
  · rw [if_neg h, if_pos]
    have : (x : ℕ) ≠ n := fun e => h (Fin.ext e)
    omega

lemma off_rot (s t : Fin k) :
    off s (finRotate k t) = if off s t + 1 < k then off s t + 1 else 0 := by
  unfold off
  rw [finRotate_apply, show t + 1 - s = (t - s) + 1 by abel]
  exact val_add_one_gen _

lemma rot_eq_of_off (s b : Fin k) (h : off s b + 1 = k) : finRotate k b = s := by
  apply off_inj s
  rw [off_rot, if_neg (by omega), off_self]

lemma off_eq_of_rot (s b : Fin k) (h : finRotate k b = s) : off s b + 1 = k := by
  have h1 := off_rot s b
  rw [h, off_self] at h1
  have := off_lt s b
  split_ifs at h1 with h2
  omega

/-- Linear reading of a trajectory from a base point where it is `false`. -/
lemma parity (γ : Traj k) (s : Fin k) (hs : γ s = false) :
    ∀ i, ∀ t, off s t = i →
      (γ t = true ↔ Odd ((flips γ).filter (fun x => off s x < i)).card) := by
  intro i
  induction i with
  | zero =>
    intro t ht
    have : t = s := off_inj s (by rw [ht, off_self])
    subst this
    simp [hs]
  | succ i ih =>
    intro t ht
    have hik : i < k := by have := off_lt s t; omega
    obtain ⟨t', ht'⟩ := exists_off s hik
    have hrot : finRotate k t' = t := by
      apply off_inj s; rw [off_rot, ht', if_pos (by have := off_lt s t; omega), ht]
    have hfil : (flips γ).filter (fun x => off s x < i + 1) =
        if t' ∈ flips γ then insert t' ((flips γ).filter (fun x => off s x < i))
        else (flips γ).filter (fun x => off s x < i) := by
      ext x
      have e : off s x < i + 1 ↔ off s x < i ∨ x = t' := by
        constructor
        · intro h
          rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
          · exact Or.inl h
          · exact Or.inr (off_inj s (h.trans ht'.symm))
        · rintro (h | rfl) <;> omega
      split_ifs with hm
      · simp only [mem_filter, mem_insert, e]
        constructor
        · rintro ⟨hx, h | rfl⟩
          · exact Or.inr ⟨hx, h⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hx, h⟩)
          · exact ⟨hm, Or.inr rfl⟩
          · exact ⟨hx, Or.inl h⟩
      · simp only [mem_filter, e]
        constructor
        · rintro ⟨hx, h | rfl⟩
          · exact ⟨hx, h⟩
          · exact absurd hx hm
        · rintro ⟨hx, h⟩; exact ⟨hx, Or.inl h⟩
    have IH := ih t' ht'
    rw [hfil, ← hrot]
    split_ifs with hm
    · have hnm : t' ∉ (flips γ).filter (fun x => off s x < i) := by
        simp [ht']
      rw [card_insert_of_notMem hnm, Nat.odd_add_one, ← IH]
      have := mem_flips.1 hm
      cases h1 : γ (finRotate k t') <;> cases h2 : γ t' <;> simp_all
    · have := mem_flips.not.1 hm
      push_neg at this
      rw [this]; exact IH

lemma card_filter_pair {x y : Fin k} (hxy : x ≠ y) (p : Fin k → Prop) [DecidablePred p] :
    (({x, y} : Finset (Fin k)).filter p).card = (if p x then 1 else 0) + (if p y then 1 else 0) := by
  rw [filter_insert, filter_singleton]
  split_ifs with h1 h2 h2 <;> simp [hxy]

/-- A trajectory that is `false` at `s` and has flips exactly `{x, y}` (in offset order) is
`true` exactly on the offsets `(off x, off y]`. -/
lemma parity_pair (γ : Traj k) (s : Fin k) (hs : γ s = false) {x y : Fin k}
    (hf : flips γ = {x, y}) (hxy : off s x < off s y) (t : Fin k) :
    γ t = true ↔ (off s x < off s t ∧ off s t ≤ off s y) := by
  rw [parity γ s hs _ t rfl, hf, card_filter_pair (fun e => by subst e; omega)]
  by_cases h1 : off s x < off s t <;> by_cases h2 : off s y < off s t <;>
    simp only [h1, h2, if_true, if_false] <;> norm_num [Nat.odd_iff] <;> omega

/-! ### Arcs -/

/-- The arc trajectory: occupied exactly at offsets `> α` from the base point `s`. -/
def arcT (s : Fin k) (α : ℕ) : Traj k := fun t => decide (α < off s t)

lemma mem_flips_arcT (s : Fin k) {α : ℕ} (hα : α + 1 < k) (t : Fin k) :
    t ∈ flips (arcT s α) ↔ (off s t = α ∨ off s t + 1 = k) := by
  rw [mem_flips]
  simp only [arcT, off_rot, ne_eq]
  have := off_lt s t
  split_ifs with h
  · simp only [decide_eq_decide]; omega
  · simp only [decide_eq_decide]; omega

lemma eq_arcT {β : Traj k} (h : (flips β).card = 2) :
    ∃ s : Fin k, ∃ α : ℕ, α + 1 < k ∧ β = arcT s α := by
  obtain ⟨x, y, hxy, hf⟩ := Finset.card_eq_two.1 h
  obtain ⟨s0, hs0⟩ : ∃ s0, β s0 = false := by
    by_contra hc
    push_neg at hc
    have : flips β = ∅ := by
      ext t; simp only [mem_flips, Finset.notMem_empty, iff_false, ne_eq, not_not]
      simp [hc]
    rw [this] at h; simp at h
  -- order the two flips from `s0`
  have key : ∀ x y : Fin k, x ≠ y → flips β = {x, y} → off s0 x < off s0 y →
      ∃ s : Fin k, ∃ α : ℕ, α + 1 < k ∧ β = arcT s α := by
    intro x y hxy hf hlt
    have hy : β y = true := (parity_pair β s0 hs0 hf hlt y).2 ⟨hlt, le_rfl⟩
    have hym : y ∈ flips β := by rw [hf]; simp
    obtain ⟨s, hsdef⟩ : ∃ s, finRotate k y = s := ⟨_, rfl⟩
    have hs : β s = false := by
      have := mem_flips.1 hym
      rw [hsdef, hy] at this; simpa using this
    have hoff : off s y + 1 = k := off_eq_of_rot s y hsdef
    have hxs : off s x < off s y := by
      have := off_lt s x
      have : off s x ≠ off s y := fun e => hxy (off_inj s e)
      omega
    refine ⟨s, off s x, by omega, funext fun t => ?_⟩
    rw [Bool.eq_iff_iff, parity_pair β s hs hf hxs t, arcT, decide_eq_true_iff]
    have := off_lt s t
    omega
  rcases lt_or_gt_of_ne (fun e => hxy (off_inj s0 e)) with hlt | hlt
  · exact key x y hxy hf hlt
  · exact key y x hxy.symm (by rw [hf, Finset.pair_comm]) hlt

/-! ### Counting compatible predecessors -/

/-- Number of flip points of `F` lying strictly inside the occupied arc of `β`. -/
def ins (β : Traj k) (F : Finset (Fin k)) : ℕ :=
  (F.filter (fun t => β t = true ∧ β (finRotate k t) = true)).card

/-- The arc trajectory occupied at offsets in `(off c, off d]`. -/
def pairT (s c d : Fin k) : Traj k := fun t => decide (off s c < off s t ∧ off s t ≤ off s d)

lemma mem_flips_pairT (s c d : Fin k) (hcd : off s c < off s d) (hd : off s d + 1 < k)
    (t : Fin k) : t ∈ flips (pairT s c d) ↔ (t = c ∨ t = d) := by
  have e : (t = c ∨ t = d) ↔ (off s t = off s c ∨ off s t = off s d) :=
    ⟨fun h => h.imp (congrArg _) (congrArg _), fun h => h.imp (off_inj s) (off_inj s)⟩
  rw [e, mem_flips]
  simp only [pairT, off_rot, ne_eq]
  have := off_lt s t
  split_ifs with h
  · simp only [decide_eq_decide]; omega
  · simp only [decide_eq_decide]; omega

lemma flips_pairT (s c d : Fin k) (hcd : off s c < off s d) (hd : off s d + 1 < k) :
    flips (pairT s c d) = {c, d} := by
  ext t; rw [mem_flips_pairT s c d hcd hd]; simp

/-- **Key counting lemma.** For the arc `β = arcT s α` and a set `G` of free flip points,
the compatible two-flip predecessors `γ` with flips in `G`, weighted by `f (ins γ G)`, sum to
`∑_{y < q-1} (q-1-y) f y`, where `q` is the number of points of `G` outside the arc of `β`. -/
theorem sum_compat (s : Fin k) {α : ℕ} (hα : α + 1 < k) (G : Finset (Fin k))
    (hG : Disjoint G (flips (arcT s α))) (f : ℕ → ℕ) :
    ∑ γ ∈ univ.filter (fun γ : Traj k => (flips γ).card = 2 ∧ flips γ ⊆ G ∧
        Compat γ (arcT s α)), f (ins γ G) =
      ∑ y ∈ range ((G.filter (fun t => off s t < α)).card - 1),
        ((G.filter (fun t => off s t < α)).card - 1 - y) * f y := by
  set Q := G.filter (fun t => off s t < α) with hQ
  have hpairs : ∑ γ ∈ univ.filter (fun γ : Traj k => (flips γ).card = 2 ∧ flips γ ⊆ G ∧
        Compat γ (arcT s α)), f (ins γ G) =
      ∑ p ∈ (Q ×ˢ Q).filter (fun p => off s p.1 < off s p.2),
        f (Q.filter (fun t => off s p.1 < off s t ∧ off s t < off s p.2)).card := by
    symm
    refine Finset.sum_bij (fun p _ => pairT s p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨c, d⟩ hp
      simp only [mem_filter, mem_product, hQ] at hp
      simp only [mem_filter, mem_univ, true_and]
      have hd : off s d + 1 < k := by omega
      rw [flips_pairT s c d hp.2 hd]
      refine ⟨card_pair (fun e => by subst e; omega), ?_, ?_⟩
      · intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        exacts [hp.1.1.1, hp.1.2.1]
      · rintro t ⟨h1, h2⟩
        simp only [pairT, arcT, decide_eq_true_eq] at h1 h2
        omega
    · rintro ⟨c, d⟩ hp ⟨c', d'⟩ hp' heq
      simp only [mem_filter, mem_product, hQ] at hp hp'
      have hf := congrArg flips heq
      simp only at hf
      rw [flips_pairT s c d hp.2 (by omega), flips_pairT s c' d' hp'.2 (by omega)] at hf
      have h1 : c ∈ ({c', d'} : Finset (Fin k)) := hf ▸ (by simp)
      have h2 : d ∈ ({c', d'} : Finset (Fin k)) := hf ▸ (by simp)
      simp only [mem_insert, mem_singleton] at h1 h2
      have hcd := hp.2
      have hcd' := hp'.2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · omega
      · rfl
      · omega
      · omega
    · intro γ hγ
      simp only [mem_filter, mem_univ, true_and] at hγ
      obtain ⟨h2, hsub, hcomp⟩ := hγ
      obtain ⟨x, y, hxy, hf⟩ := Finset.card_eq_two.1 h2
      obtain ⟨b, hb⟩ := exists_off s (i := k - 1) (by have := NeZero.pos k; omega)
      have hbβ : b ∈ flips (arcT s α) := (mem_flips_arcT s hα b).2 (Or.inr (by omega))
      have hbtrue : arcT s α b = true := by simp only [arcT, decide_eq_true_eq]; omega
      have hγb : γ b = false := by
        cases h : γ b
        · rfl
        · exact absurd ⟨h, hbtrue⟩ (hcomp b)
      have hbG : b ∉ flips γ := fun h => Finset.disjoint_left.1 hG (hsub h) hbβ
      have hrotb : finRotate k b = s := rot_eq_of_off s b (by omega)
      have hγs : γ s = false := by
        rw [← hrotb]
        have := mem_flips.not.1 hbG
        push_neg at this
        rw [this, hγb]
      -- order the two flips
      have key : ∀ x y : Fin k, x ≠ y → flips γ = {x, y} → off s x < off s y →
          ∃ a, ∃ ha : a ∈ (Q ×ˢ Q).filter (fun p => off s p.1 < off s p.2),
            pairT s a.1 a.2 = γ := by
        intro x y hxy hf hlt
        have hpar := parity_pair γ s hγs hf hlt
        have hxG : x ∈ G := hsub (by rw [hf]; simp)
        have hyG : y ∈ G := hsub (by rw [hf]; simp)
        have hyα : off s y < α := by
          have hy1 : γ y = true := (hpar y).2 ⟨hlt, le_rfl⟩
          have hy2 : ¬ α < off s y := by
            intro h
            exact hcomp y ⟨hy1, by simp only [arcT, decide_eq_true_eq]; exact h⟩
          have hy3 : off s y ≠ α := by
            intro h
            exact Finset.disjoint_left.1 hG hyG ((mem_flips_arcT s hα y).2 (Or.inl h))
          omega
        refine ⟨(x, y), ?_, ?_⟩
        · simp only [mem_filter, mem_product, hQ]
          exact ⟨⟨⟨hxG, by omega⟩, hyG, hyα⟩, hlt⟩
        · funext t
          rw [Bool.eq_iff_iff, hpar t]
          simp [pairT]
      rcases lt_or_gt_of_ne (fun e => hxy (off_inj s e)) with hlt | hlt
      · exact key x y hxy hf hlt
      · exact key y x hxy.symm (by rw [hf, Finset.pair_comm]) hlt
    · rintro ⟨c, d⟩ hp
      simp only [mem_filter, mem_product, hQ] at hp
      congr 1
      unfold ins
      congr 1
      ext t
      simp only [mem_filter, hQ, pairT, decide_eq_true_eq, off_rot]
      have := off_lt s t
      constructor
      · rintro ⟨⟨hG', h0⟩, h1, h2⟩
        refine ⟨hG', ⟨h1, by omega⟩, ?_⟩
        rw [if_pos (by omega)]; omega
      · rintro ⟨hG', ⟨h1, h2⟩, h3⟩
        split_ifs at h3 with h4
        · exact ⟨⟨hG', by omega⟩, h1, by omega⟩
        · omega
  rw [hpairs]
  -- transport to natural numbers
  have hinj : Set.InjOn (off s) (Q : Set (Fin k)) := fun a _ b _ h => off_inj s h
  have hcard : (Q.image (off s)).card = Q.card := card_image_of_injOn hinj
  rw [← hcard, ← sum_pairs (Q.image (off s)) f, sum_filter, sum_product, sum_image hinj]
  refine sum_congr rfl (fun c _ => ?_)
  have e1 : (Q.image (off s)).filter (fun z => off s c < z) =
      (Q.filter (fun d => off s c < off s d)).image (off s) := filter_image
  have e2 : ∀ d, ((Q.image (off s)).filter (fun w => off s c < w ∧ w < off s d)).card =
      (Q.filter (fun t => off s c < off s t ∧ off s t < off s d)).card := by
    intro d
    rw [filter_image, card_image_of_injOn (fun a _ b _ h => off_inj s h)]
  rw [e1, sum_image (fun a _ b _ h => off_inj s h),
    sum_filter (fun d => off s c < off s d)]
  refine sum_congr rfl (fun d _ => ?_)
  split_ifs with h
  · rw [e2]
  · rfl

lemma ins_sdiff (β : Traj k) (F : Finset (Fin k)) : ins β F = ins β (F \ flips β) := by
  unfold ins
  congr 1
  ext t
  simp only [mem_filter, mem_sdiff]
  constructor
  · rintro ⟨hF, h1, h2⟩
    exact ⟨⟨hF, fun hf => (mem_flips.1 hf) (by rw [h1, h2])⟩, h1, h2⟩
  · rintro ⟨⟨hF, -⟩, h⟩
    exact ⟨hF, h⟩

/-- **Reduction of the chain recursion to the triangle `W`.** -/
theorem cnt_eq_W (j : ℕ) : ∀ (β : Traj k) (F : Finset (Fin k)), (flips β).card = 2 →
    flips β ⊆ F → F.card = 2 * (j + 1) → cnt (j + 1) β F = W (j + 1) (ins β F) := by
  induction j with
  | zero =>
    intro β F h2 hs hF
    have he : flips β = F := eq_of_subset_of_card_le hs (by omega)
    have hi : ins β F = 0 := by
      rw [ins, card_eq_zero, filter_eq_empty_iff]
      rintro t ht ⟨h1, h2⟩
      rw [← he] at ht
      exact (mem_flips.1 ht) (by rw [h1, h2])
    simp only [cnt]
    rw [if_pos ⟨he, by omega⟩, hi]
    rfl
  | succ j ih =>
    intro β F h2 hs hF
    obtain ⟨s, α, hα, rfl⟩ := eq_arcT h2
    set G := F \ flips (arcT s α) with hG
    have hGc : G.card = 2 * (j + 1) := by
      rw [hG, card_sdiff_of_subset hs]; omega
    have step1 : cnt (j + 1 + 1) (arcT s α) F =
        ∑ γ ∈ univ.filter (fun γ : Traj k => (flips γ).card = 2 ∧ flips γ ⊆ G ∧
          Compat γ (arcT s α)), W (j + 1) (ins γ G) := by
      simp only [cnt]
      rw [if_pos ⟨hs, h2⟩, ← hG]
      have hterm : ∀ γ : Traj k, (if Compat γ (arcT s α) then cnt (j + 1) γ G else 0) =
          if ((flips γ).card = 2 ∧ flips γ ⊆ G ∧ Compat γ (arcT s α)) then
            W (j + 1) (ins γ G) else 0 := by
        intro γ
        by_cases hc : Compat γ (arcT s α)
        · rw [if_pos hc]
          by_cases hc2 : (flips γ).card = 2
          · by_cases hsub : flips γ ⊆ G
            · rw [if_pos ⟨hc2, hsub, hc⟩]; exact ih γ G hc2 hsub hGc
            · rw [if_neg (fun h => hsub h.2.1)]; exact cnt_not_subset hsub
          · rw [if_neg (fun h => hc2 h.1)]; exact cnt_card_ne_two hc2
        · rw [if_neg hc, if_neg (fun h => hc h.2.2)]
      rw [sum_congr rfl (fun γ _ => hterm γ),
        sum_filter (fun γ : Traj k => (flips γ).card = 2 ∧ flips γ ⊆ G ∧ Compat γ (arcT s α))]
      refine sum_filter_of_ne (fun γ _ hne => ?_)
      have : (flips γ).card = 2 := by
        by_contra hcon; exact hne (if_neg (fun h => hcon h.1))
      exact Finset.card_pos.1 (by omega)
    rw [step1, sum_compat s hα G sdiff_disjoint (W (j + 1))]
    have hpart : (G.filter (fun t => off s t < α)).card + ins (arcT s α) F = G.card := by
      rw [ins_sdiff, ← hG, ins,
        ← card_filter_add_card_filter_not (s := G) (fun t => off s t < α)]
      congr 1
      apply congrArg
      apply filter_congr
      intro t ht
      have hnf : t ∉ flips (arcT s α) := (mem_sdiff.1 ht).2
      rw [mem_flips_arcT s hα t] at hnf
      simp only [arcT, decide_eq_true_eq, off_rot]
      have := off_lt s t
      rw [if_pos (by omega)]
      omega
    have hq : (G.filter (fun t => off s t < α)).card = 2 * (j + 1) - ins (arcT s α) F := by
      omega
    rw [hq]
    rfl

lemma ins_arcT (s : Fin k) {α : ℕ} (hα : α + 1 < k) : ins (arcT s α) univ = k - 2 - α := by
  unfold ins
  have h1 : (univ.filter fun t => arcT s α t = true ∧ arcT s α (finRotate k t) = true) =
      univ.filter (fun t => α < off s t ∧ off s t + 1 < k) := by
    apply filter_congr
    intro t _
    simp only [arcT, off_rot, decide_eq_true_eq]
    split_ifs <;> omega
  rw [h1, card_filter]
  have h2 : (∑ t : Fin k, if α < off s t ∧ off s t + 1 < k then 1 else 0) =
      ∑ i : Fin k, if α < i.val ∧ i.val + 1 < k then 1 else 0 :=
    Equiv.sum_comp (Equiv.subRight s) (fun i : Fin k => if α < i.val ∧ i.val + 1 < k then 1 else 0)
  rw [h2, Fin.sum_univ_eq_sum_range (fun i => if α < i ∧ i + 1 < k then 1 else 0) k,
    ← card_filter]
  have h3 : (range k).filter (fun i => α < i ∧ i + 1 < k) = Ioo α (k - 1) := by
    ext i; simp only [mem_filter, mem_range, mem_Ioo]; omega
  rw [h3, Nat.card_Ioo]
  omega

lemma card_flips_arcT (s : Fin k) {α : ℕ} (hα : α + 1 < k) : (flips (arcT s α)).card = 2 := by
  obtain ⟨a, ha⟩ := exists_off s (i := α) (by omega)
  obtain ⟨b, hb⟩ := exists_off s (i := k - 1) (by omega)
  have : flips (arcT s α) = {a, b} := by
    ext t
    rw [mem_flips_arcT s hα t]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inl (off_inj s (h.trans ha.symm))
      · exact Or.inr (off_inj s (by omega))
    · rintro (rfl | rfl) <;> omega
  rw [this, card_pair (fun e => by subst e; omega)]

lemma arcT_injOn :
    Set.InjOn (fun p : Fin k × ℕ => arcT p.1 p.2)
      ↑((univ : Finset (Fin k)) ×ˢ range (k - 1)) := by
  rintro ⟨s, α⟩ hp ⟨s', α'⟩ hp' heq
  simp only [coe_product, coe_univ, coe_range, Set.mem_prod, Set.mem_univ, Set.mem_Iio,
    true_and] at hp hp'
  simp only at heq
  obtain ⟨b, hb⟩ := exists_off s (i := k - 1) (by omega)
  have hbm : b ∈ flips (arcT s' α') := by
    rw [← heq]; exact (mem_flips_arcT s (by omega) b).2 (Or.inr (by omega))
  rw [mem_flips_arcT s' (by omega) b] at hbm
  have hbt : arcT s α b = true := by simp only [arcT, decide_eq_true_eq]; omega
  have hss : s = s' := by
    rcases hbm with h | h
    · rw [heq] at hbt; simp [arcT, h] at hbt
    · rw [← rot_eq_of_off s b (by omega), rot_eq_of_off s' b h]
  subst hss
  rcases lt_trichotomy α α' with h | h | h
  · obtain ⟨t, ht⟩ := exists_off s (i := α') (by omega)
    have := congrFun heq t
    simp [arcT, ht, h] at this
  · rw [h]
  · obtain ⟨t, ht⟩ := exists_off s (i := α) (by omega)
    have := congrFun heq t
    simp [arcT, ht, h] at this

lemma image_arcT :
    (univ ×ˢ range (k - 1)).image (fun p : Fin k × ℕ => arcT p.1 p.2) =
      univ.filter (fun β : Traj k => (flips β).card = 2) := by
  ext β
  simp only [mem_image, mem_product, mem_univ, mem_range, true_and, mem_filter, Prod.exists]
  constructor
  · rintro ⟨s, α, hα, rfl⟩
    exact card_flips_arcT s (by omega)
  · intro h
    obtain ⟨s, α, hα, rfl⟩ := eq_arcT h
    exact ⟨s, α, by omega, rfl⟩

end Offsets

/-- **Main combinatorial theorem.** `chainCount m = 2m · u m` for every `m ≥ 1`, where
`u m = ∑_{p ≤ 2m-2} W m p` is given by the explicit triangle recursion `W`. -/
theorem chainCount_eq_two_mul_u (m : ℕ) : chainCount (m + 1) = 2 * (m + 1) * u (m + 1) := by
  have : NeZero (2 * (m + 1)) := ⟨by omega⟩
  unfold chainCount
  have h1 : ∑ β ∈ univ.filter (fun β : Traj (2 * (m + 1)) => (flips β).Nonempty),
      cnt (m + 1) β univ =
      ∑ β ∈ univ.filter (fun β : Traj (2 * (m + 1)) => (flips β).card = 2),
        W (m + 1) (ins β univ) := by
    rw [sum_filter (fun β : Traj (2 * (m + 1)) => (flips β).card = 2)]
    calc ∑ β ∈ univ.filter (fun β : Traj (2 * (m + 1)) => (flips β).Nonempty),
          cnt (m + 1) β univ
        = ∑ β ∈ univ.filter (fun β : Traj (2 * (m + 1)) => (flips β).Nonempty),
          (if (flips β).card = 2 then W (m + 1) (ins β univ) else 0) := by
          refine sum_congr rfl (fun β _ => ?_)
          by_cases h2 : (flips β).card = 2
          · rw [if_pos h2]
            exact cnt_eq_W m β univ h2 (subset_univ _) (by simp)
          · rw [if_neg h2]; exact cnt_card_ne_two h2
      _ = _ := by
          refine sum_filter_of_ne (fun β _ hne => ?_)
          have : (flips β).card = 2 := by
            by_contra hcon; exact hne (if_neg hcon)
          exact Finset.card_pos.1 (by omega)
  rw [h1, ← image_arcT, sum_image arcT_injOn, sum_product]
  have h2 : ∀ s : Fin (2 * (m + 1)), ∑ α ∈ range (2 * (m + 1) - 1),
      W (m + 1) (ins (arcT s α) univ) = u (m + 1) := by
    intro s
    rw [u, ← sum_range_reflect]
    refine sum_congr rfl (fun α hα => ?_)
    rw [mem_range] at hα
    rw [ins_arcT s (by omega)]
    congr 1
    omega
  rw [sum_congr rfl (fun s _ => h2 s), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### Fast evaluation of the triangle and kernel-checked values -/

/-- One step of the triangle on lists. -/
def nextRow (j : ℕ) (r : List ℕ) : List ℕ :=
  (List.range (2 * j + 1)).map
    (fun p => ∑ y ∈ range (2 * j - p - 1), (2 * j - p - 1 - y) * r.getD y 0)

/-- Row `j` of the triangle, as a list. -/
def rowW : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | j + 2 => nextRow (j + 1) (rowW (j + 1))

lemma rowW_getD : ∀ j p, (rowW j).getD p 0 = W j p
  | 0, p => by simp [rowW, W]
  | 1, p => by cases p <;> simp [rowW, W]
  | j + 2, p => by
    simp only [rowW, nextRow]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases hp : p < 2 * (j + 1) + 1
    · rw [List.getElem?_range hp]
      simp only [Option.map_some, Option.getD_some]
      simp only [rowW_getD (j + 1)]
      rfl
    · rw [List.getElem?_eq_none (by simpa using hp)]
      simp only [Option.map_none, Option.getD_none]
      have : 2 * (j + 1) - p - 1 = 0 := by omega
      simp [W, this]

/-- `u` computed through the list rows. -/
def uFast (m : ℕ) : ℕ := ∑ p ∈ range (2 * m - 1), (rowW m).getD p 0

lemma u_eq_uFast (m : ℕ) : u m = uFast m := by
  simp only [u, uFast, rowW_getD]

/-- Kernel-checked values `chainCount m` for `m = 4, …, 12`, obtained from
`chainCount m = 2m · u m` (these were previously only known numerically). -/
theorem chainCount_values :
    chainCount 4 = 568 ∧ chainCount 5 = 14560 ∧ chainCount 6 = 546492 ∧
    chainCount 7 = 28289184 ∧ chainCount 8 = 1930982576 ∧ chainCount 9 = 168054225408 ∧
    chainCount 10 = 18162775533620 ∧ chainCount 11 = 2386566000479232 ∧
    chainCount 12 = 374681088289208424 := by
  simp only [show (4 : ℕ) = 3 + 1 from rfl, show (5 : ℕ) = 4 + 1 from rfl,
    show (6 : ℕ) = 5 + 1 from rfl, show (7 : ℕ) = 6 + 1 from rfl, show (8 : ℕ) = 7 + 1 from rfl,
    show (9 : ℕ) = 8 + 1 from rfl, show (10 : ℕ) = 9 + 1 from rfl,
    show (11 : ℕ) = 10 + 1 from rfl, show (12 : ℕ) = 11 + 1 from rfl,
    chainCount_eq_two_mul_u, u_eq_uFast]
  decide

/-- The sign pattern `ε_j = 1, -1, -1, 1, …` (period 4): `ε_j = Re(i^j) - Im(i^j)`. -/
def eps (j : ℕ) : ℤ := if j % 4 = 0 ∨ j % 4 = 3 then 1 else -1

/-- The linear recurrence equivalent to the (corrected) EGF identity
`D(s) · ∑ c_m s^{2m}/(2m)! = 2s sinh(s/2) cos(s/2)` (coefficient of `s^{2m}/(2m)!`, divided by
`2m`, times `2^{m-1}`):
`∑_{j<m} C(2m-1, 2j) ε_j 2^{m-1-j} u_{m-j} = ε_{m-1}`. -/
def recurrenceHolds (m : ℕ) : Prop :=
  ∑ j ∈ range m, ((Nat.choose (2 * m - 1) (2 * j) : ℤ) * eps j * 2 ^ (m - 1 - j) *
    (u (m - j) : ℤ)) = eps (m - 1)

instance (m : ℕ) : Decidable (recurrenceHolds m) := by
  unfold recurrenceHolds; infer_instance

/-- Kernel check of the recurrence for `1 ≤ m ≤ 15`. -/
theorem recurrence_upto_15 : ∀ m ∈ Finset.Icc 1 15, recurrenceHolds m := by
  intro m hm
  have h : ∀ m ∈ Finset.Icc 1 15, ∑ j ∈ range m, ((Nat.choose (2 * m - 1) (2 * j) : ℤ) * eps j *
      2 ^ (m - 1 - j) * (uFast (m - j) : ℤ)) = eps (m - 1) := by decide
  unfold recurrenceHolds
  simp only [u_eq_uFast]
  exact h m hm

end APEX.PXP.ChainEGF

