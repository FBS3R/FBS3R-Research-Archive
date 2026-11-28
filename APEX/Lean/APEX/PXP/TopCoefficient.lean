/-
# The top coefficient of the PXP moment numerator, exactly

Setting: `P_m` is the numerator in `∑ₙ Tr Aₙ^{2m} zⁿ = P_m / (1 - z - z²)^{m+1}`
(`APEX.PXP.pxp_moment_rational`), with `natDegree P_m = 3m - 2` (`APEX.PXP.pxp_numerator_natDegree`).

## Proved for every `m ≥ 1`
* `pxp_top_coeff`: `P_m.coeff (3m-2) = (-1)^(m-1) · chainCount m`, where `chainCount m` is given
  by the recursion `cnt` (`cnt 1 β F = [flips β = F, |F| = 2]`,
  `cnt (j+2) β F = [flips β ⊆ F, |flips β| = 2] · Σ_{γ flipping, Compat γ β} cnt (j+1) γ (F \ flips β)`).
* `cnt_eq_card`, `chainCount_eq_card`: `chainCount m = #(chains m)`, where `chains m` is the
  explicit finite set of tuples `w : Fin m → Traj (2m)` (cyclic temporal trajectories of `m` sites
  with `2m` time steps) such that
  1. every `w i` has exactly two flips,
  2. the flip sets of distinct sites are disjoint,
  3. together they cover all `2m` times,
  4. consecutive sites are blockade-compatible (`Compat (w i) (w (i+1))`).
* `pxp_top_coeff_chains`: `P_m.coeff (3m-2) = (-1)^(m-1) · #(chains m)`.
  (Equivalently, `chains m` is in bijection with closed walks of length `2m` on the Fibonacci
  cube `Γ_m` flipping every site exactly twice; that bijection is NOT formalized here.)

## Checked by kernel evaluation (`decide`)
`chainCount 1 = 2`, `chainCount 2 = 4`, `chainCount 3 = 36`.

## Not formalized
The closed form of the exponential generating function and the asymptotics (see the report).
-/
import APEX.PXP.Degree

namespace APEX.PXP.TopCoefficient

open Finset PowerSeries APEX.PXP

variable {k : ℕ}

/-- `cnt j β F` : number of chains `(β₁, …, β_j = β)` of trajectories with exactly two flips
each, whose flip sets are disjoint with union `F`, consecutive members blockade-compatible
(`Compat βᵢ βᵢ₊₁`). Defined by recursion on the length `j`. -/
def cnt : ℕ → Traj k → Finset (Fin k) → ℕ
  | 0, _, _ => 0
  | 1, β, F => if flips β = F ∧ F.card = 2 then 1 else 0
  | j + 2, β, F =>
    if flips β ⊆ F ∧ (flips β).card = 2 then
      ∑ γ ∈ univ.filter (fun γ : Traj k => (flips γ).Nonempty),
        (if Compat γ β then cnt (j + 1) γ (F \ flips β) else 0)
    else 0

lemma cnt_card {j : ℕ} {β : Traj k} {F : Finset (Fin k)} (h : cnt j β F ≠ 0) :
    F.card = 2 * j := by
  induction j generalizing β F with
  | zero => exact absurd rfl h
  | succ j ih =>
    rcases j with _ | j
    · simp only [cnt] at h
      split_ifs at h with hc
      · exact hc.2
      · exact absurd rfl h
    · simp only [cnt] at h
      split_ifs at h with hc
      · obtain ⟨γ, -, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        split_ifs at hγ
        · have := ih hγ
          rw [Finset.card_sdiff_of_subset hc.1, hc.2] at this
          have := Finset.card_le_card hc.1
          omega
        · exact absurd rfl hγ
      · exact absurd rfl h

lemma cnt_not_subset {j : ℕ} {β : Traj k} {F : Finset (Fin k)} (h : ¬ flips β ⊆ F) :
    cnt j β F = 0 := by
  rcases j with _ | _ | j
  · rfl
  · simp only [cnt]; rw [if_neg]; rintro ⟨rfl, -⟩; exact h subset_rfl
  · simp only [cnt]; rw [if_neg]; rintro ⟨h', -⟩; exact h h'

lemma cnt_card_ne_two {j : ℕ} {β : Traj k} {F : Finset (Fin k)} (h : (flips β).card ≠ 2) :
    cnt j β F = 0 := by
  rcases j with _ | _ | j
  · rfl
  · simp only [cnt]; rw [if_neg]; rintro ⟨rfl, h'⟩; exact h h'
  · simp only [cnt]; rw [if_neg]; rintro ⟨-, h'⟩; exact h h'

/-- **Exact top coefficient of every trajectory series.** -/
theorem goodT_exact [NeZero k] :
    ∀ (c : ℕ) (F' : Finset (Fin k)), F'.card = c → ∀ h' : ℕ, F'.card = 2 * h' → 1 ≤ h' →
      ∀ β' : Traj k, (flips β').Nonempty →
        GoodT (G β' F') h' (3 * h' - 2) ((-1) ^ (h' - 1) * (cnt h' β' F' : ℤ)) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro F' hc h' hF'2 hh'1 β' hβ'
  have hgood := good_active c F' hc β' hβ' (by omega)
  by_cases hs : flips β' ⊆ F'
  swap
  · rw [G_eq_zero_of_not_subset hs, cnt_not_subset hs]
    simpa using GoodT.zero h' (3 * h' - 2)
  set F := F' \ flips β' with hFdef
  have hcardF : F.card + (flips β').card = F'.card := by
    rw [hFdef, Finset.card_sdiff_of_subset hs]
    have := Finset.card_le_card hs
    omega
  have h2β := two_le_card_flips hβ'
  obtain ⟨rβ, hrβ⟩ := card_flips_even β'
  by_cases hF0 : F = ∅
  · have hzD : G β' F' * D = X := by
      rw [G_active hβ' hs]
      have hA : ∑ β ∈ univ.filter (fun β : Traj k => (flips β).Nonempty),
          (if Compat β β' then G β F else 0) = 0 := by
        refine Finset.sum_eq_zero (fun β hβ => ?_)
        rw [hF0, G_eq_zero_of_card_lt (mem_filter.1 hβ).2 (by simp)]
        simp
      rw [← hFdef, hA, add_zero, hF0, E_empty]
      have hT := T_mul_D (k := k) ∅
      rw [A_empty, E_empty] at hT
      have hz := G_zero (k := k) ∅
      rw [E_empty] at hz
      unfold D at hT ⊢
      linear_combination X * (1 - X - X ^ 2) * hz + X ^ 2 * hT
    have hFe : flips β' = F' :=
      le_antisymm hs (Finset.sdiff_eq_empty_iff_subset.1 hF0)
    by_cases hh1 : h' = 1
    · subst hh1
      have : cnt 1 β' F' = 1 := by
        simp only [cnt]; rw [if_pos ⟨hFe, by omega⟩]
      rw [this]
      exact ⟨Polynomial.X, Polynomial.natDegree_X_le, by rw [pow_one, hzD, Polynomial.coe_X],
        by simp⟩
    · have h0 : cnt h' β' F' = 0 := cnt_card_ne_two (by rw [hFe]; omega)
      rw [h0, Nat.cast_zero, mul_zero]
      have hg : Good (G β' F') 1 1 :=
        ⟨Polynomial.X, Polynomial.natDegree_X_le, by rw [pow_one, hzD, Polynomial.coe_X]⟩
      have := hg.lift_many (h' - 1)
      rw [show 1 + (h' - 1) = h' by omega] at this
      exact GoodT.of_good_lt this (by omega)
  · have hFpos : 0 < F.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hF0)
    set h := F.card / 2 with hh
    have hF2h : F.card = 2 * h := by omega
    have hlt : F.card < c := by omega
    have hh1 : 1 ≤ h := by omega
    have hhh : h + 1 ≤ h' := by omega
    have IH : ∀ β : Traj k, (flips β).Nonempty →
        GoodT (G β F) h (3 * h - 2) ((-1) ^ (h - 1) * (cnt h β F : ℤ)) :=
      fun β hβ => ih F.card hlt F rfl h hF2h hh1 β hβ
    have hE : E F = 0 := E_of_ne hF0
    have hT := T_mul_D F
    rw [hE, zero_mul, add_zero] at hT
    have hAgood : Good (A F) h (3 * h - 2) :=
      Good.sum _ _ (fun β hβ => (IH β (mem_filter.1 hβ).2).toGood)
    have hTgood : Good (T F) (h + 1) (3 * h - 2) := hAgood.div hT
    have hz := G_zero F
    rw [hE, zero_add] at hz
    have hzT : GoodT (G zero F) (h + 1) (3 * h) 0 := by
      rw [hz]; exact GoodT.of_good_lt hTgood.X_mul (by omega)
    have hsum : GoodT (∑ β ∈ univ.filter (fun β : Traj k => (flips β).Nonempty),
        (if Compat β β' then G β F else 0)) (h + 1) (3 * h)
        (∑ β ∈ univ.filter (fun β : Traj k => (flips β).Nonempty),
          (if Compat β β' then -((-1) ^ (h - 1) * (cnt h β F : ℤ)) else 0)) := by
      refine GoodT.sum _ _ _ (fun β hβ => ?_)
      split_ifs
      · have := (IH β (mem_filter.1 hβ).2).lift
        rwa [show 3 * h - 2 + 2 = 3 * h by omega] at this
      · exact GoodT.zero _ _
    have hG' : GoodT (G β' F') (h + 1) (3 * h + 1)
        (0 + ∑ β ∈ univ.filter (fun β : Traj k => (flips β).Nonempty),
          (if Compat β β' then -((-1) ^ (h - 1) * (cnt h β F : ℤ)) else 0)) := by
      rw [G_active hβ' hs, ← hFdef, hE, zero_add]
      exact (hzT.add hsum).X_mul
    by_cases hhe : h' = h + 1
    · subst hhe
      have hc2 : (flips β').card = 2 := by omega
      obtain ⟨j, hj⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
      have hval : (0 + ∑ β ∈ univ.filter (fun β : Traj k => (flips β).Nonempty),
          (if Compat β β' then -((-1) ^ (h - 1) * (cnt h β F : ℤ)) else 0)) =
          (-1) ^ (h + 1 - 1) * (cnt (h + 1) β' F' : ℤ) := by
        rw [hj]
        simp only [cnt]
        rw [if_pos ⟨hs, hc2⟩, ← hFdef, Nat.cast_sum, Finset.mul_sum, zero_add]
        refine Finset.sum_congr rfl (fun β _ => ?_)
        split_ifs
        · simp [pow_succ]
        · simp
      rw [← hval, show 3 * (h + 1) - 2 = 3 * h + 1 by omega]
      exact hG'
    · have hne2 : (flips β').card ≠ 2 := by omega
      rw [cnt_card_ne_two hne2, Nat.cast_zero, mul_zero]
      have := hG'.toGood.lift_many (h' - (h + 1))
      rw [show h + 1 + (h' - (h + 1)) = h' by omega] at this
      exact GoodT.of_good_lt this (by omega)

/-- The chain count `c_m`: chains of `m` two-flip trajectories on `Fin (2m)` with disjoint flip
sets covering all times and consecutive members compatible. -/
def chainCount (m : ℕ) : ℕ :=
  ∑ β ∈ univ.filter (fun β : Traj (2 * m) => (flips β).Nonempty), cnt m β univ

/-- **Top coefficient theorem.** For every `m ≥ 1`, the coefficient of `z^(3m-2)` in the
numerator `P_m` equals `(-1)^(m-1) · c_m`. -/
theorem pxp_top_coeff (m : ℕ) (hm : 1 ≤ m) (P : Polynomial ℤ)
    (hP : PowerSeries.mk (fun n => M (2 * m) n) * (1 - X - X ^ 2) ^ (m + 1) = (P : PowerSeries ℤ)) :
    P.coeff (3 * m - 2) = (-1) ^ (m - 1) * (chainCount m : ℤ) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hcard : (univ : Finset (Fin (2 * m))).card = 2 * m := by simp
  have hA : GoodT (A (univ : Finset (Fin (2 * m)))) m (3 * m - 2)
      (∑ β ∈ univ.filter (fun β : Traj (2 * m) => (flips β).Nonempty),
        (-1) ^ (m - 1) * (cnt m β univ : ℤ)) :=
    GoodT.sum _ _ _ (fun β hβ =>
      goodT_exact (2 * m) univ hcard m hcard hm β (mem_filter.1 hβ).2)
  have hT := T_mul_D (univ : Finset (Fin (2 * m)))
  rw [E_of_ne (by simp [Finset.univ_eq_empty_iff]), zero_mul, add_zero] at hT
  obtain ⟨P', hP', hPe, hc⟩ := hA.div hT
  have hPP : P = P' := by
    have h1 := hP
    rw [series_M_eq_T] at h1
    unfold D at hPe
    exact Polynomial.coe_inj.1 (h1.symm.trans hPe)
  subst hPP
  rw [hc, ← Finset.mul_sum, chainCount, Nat.cast_sum]

/-- `w` is a chain with total flip set `F`. -/
def IsChain (F : Finset (Fin k)) {n : ℕ} (w : Fin n → Traj k) : Prop :=
  (∀ i, (flips (w i)).card = 2) ∧ (∀ i j, i ≠ j → Disjoint (flips (w i)) (flips (w j))) ∧
  (∀ t, t ∈ F ↔ ∃ i, t ∈ flips (w i)) ∧ (∀ i j : Fin n, j.val = i.val + 1 → Compat (w i) (w j))

lemma isChain_snoc {F : Finset (Fin k)} {n : ℕ} (v : Fin n → Traj k) (β : Traj k) :
    IsChain F (Fin.snoc v β : Fin (n + 1) → Traj k) ↔
      (flips β).card = 2 ∧ flips β ⊆ F ∧ IsChain (F \ flips β) v ∧
        (∀ i : Fin n, i.val + 1 = n → Compat (v i) β) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hb : (flips β).card = 2 := by simpa using h1 (Fin.last n)
    have hdisj : ∀ i : Fin n, Disjoint (flips (v i)) (flips β) := by
      intro i
      have := h2 i.castSucc (Fin.last n) (Fin.castSucc_lt_last i).ne
      simpa using this
    refine ⟨hb, fun t ht => (h3 t).2 ⟨Fin.last n, by simpa using ht⟩, ⟨fun i => by
      simpa using h1 i.castSucc, fun i j hij => by
      simpa using h2 i.castSucc j.castSucc (fun e => hij (Fin.castSucc_injective _ e)), ?_, ?_⟩, ?_⟩
    · intro t
      rw [mem_sdiff, h3, Fin.exists_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      constructor
      · rintro ⟨h | h, hn⟩
        · exact h
        · exact absurd h hn
      · intro ⟨i, hi⟩
        exact ⟨Or.inl ⟨i, hi⟩, fun hb' => Finset.disjoint_left.1 (hdisj i) hi hb'⟩
    · intro i j hij
      have := h4 i.castSucc j.castSucc (by simpa using hij)
      simpa using this
    · intro i hi
      have := h4 i.castSucc (Fin.last n) (by simp; omega)
      simpa using this
  · rintro ⟨hb, hs, ⟨h1, h2, h3, h4⟩, h5⟩
    have hsub : ∀ i t, t ∈ flips (v i) → t ∈ F \ flips β := fun i t ht => (h3 t).2 ⟨i, ht⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) <;> simp [hb, h1]
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact Finset.disjoint_left.2 fun t h h' => (mem_sdiff.1 (hsub j t h')).2 h
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact Finset.disjoint_left.2 fun t h h' => (mem_sdiff.1 (hsub i t h)).2 h'
        | cast j =>
          simp only [Fin.snoc_castSucc]
          exact h2 i j (fun e => hij (by rw [e]))
    · intro t
      rw [Fin.exists_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      constructor
      · intro ht
        by_cases htb : t ∈ flips β
        · exact Or.inr htb
        · exact Or.inl ((h3 t).1 (mem_sdiff.2 ⟨ht, htb⟩))
      · rintro (⟨i, hi⟩ | h)
        · exact (mem_sdiff.1 (hsub i t hi)).1
        · exact hs h
    · intro i j hij
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => simp at hij
        | cast i =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact h5 i (by simp at hij; omega)
      | cast j =>
        induction i using Fin.lastCases with
        | last => simp at hij; omega
        | cast i =>
          simp only [Fin.snoc_castSucc]
          exact h4 i j (by simpa using hij)

open Classical in
/-- The explicit finite set of chains of length `n` ending in `β` with total flip set `F`. -/
noncomputable def chainsEnding (n : ℕ) (β : Traj k) (F : Finset (Fin k)) :
    Finset (Fin (n + 1) → Traj k) :=
  univ.filter (fun w => w (Fin.last n) = β ∧ IsChain F w)

lemma cnt_eq_card (n : ℕ) : ∀ (β : Traj k) (F : Finset (Fin k)),
    cnt (n + 1) β F = (chainsEnding n β F).card := by
  classical
  induction n with
  | zero =>
    intro β F
    have : chainsEnding 0 β F = if flips β = F ∧ F.card = 2 then {fun _ => β} else ∅ := by
      ext w
      simp only [chainsEnding, mem_filter, mem_univ, true_and]
      have hw : w = fun _ => w (Fin.last 0) := funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
      split_ifs with hc
      · rw [mem_singleton]
        constructor
        · rintro ⟨h, -⟩; rw [hw, h]
        · rintro rfl
          refine ⟨rfl, fun _ => by rw [← hc.1] at hc; exact hc.2, fun i j hij => absurd
            (by rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]) hij, fun t => ?_, fun i j hij => by omega⟩
          simp [← hc.1]
      · simp only [Finset.notMem_empty, iff_false, not_and]
        rintro rfl ⟨h1, -, h3, -⟩
        apply hc
        have hF : flips (w (Fin.last 0)) = F := by
          ext t; rw [h3 t]
          constructor
          · intro h; exact ⟨Fin.last 0, h⟩
          · rintro ⟨i, hi⟩; rwa [Fin.fin_one_eq_zero i] at hi
        exact ⟨hF, by rw [← hF]; exact h1 _⟩
    rw [this]; simp only [cnt]; split_ifs <;> simp
  | succ n ih =>
    intro β F
    -- chains ending in β are snocs of chains
    set T := univ.filter (fun v : Fin (n + 1) → Traj k =>
      IsChain (F \ flips β) v ∧ Compat (v (Fin.last n)) β) with hT
    have himg : chainsEnding (n + 1) β F =
        if flips β ⊆ F ∧ (flips β).card = 2 then T.image (fun v => Fin.snoc v β) else ∅ := by
      ext w
      simp only [chainsEnding, mem_filter, mem_univ, true_and]
      split_ifs with hc
      · rw [mem_image]
        constructor
        · rintro ⟨hl, hch⟩
          refine ⟨Fin.init w, ?_, ?_⟩
          · rw [← Fin.snoc_init_self w, hl, isChain_snoc] at hch
            simp only [hT, mem_filter, mem_univ, true_and]
            exact ⟨hch.2.2.1, hch.2.2.2 (Fin.last n) (by simp)⟩
          · rw [← hl, Fin.snoc_init_self]
        · rintro ⟨v, hv, rfl⟩
          simp only [hT, mem_filter, mem_univ, true_and] at hv
          refine ⟨by simp, ?_⟩
          rw [isChain_snoc]
          refine ⟨hc.2, hc.1, hv.1, fun i hi => ?_⟩
          have : i = Fin.last n := Fin.ext (by simp; omega)
          rw [this]; exact hv.2
      · simp only [Finset.notMem_empty, iff_false, not_and]
        rintro hl hch
        rw [← Fin.snoc_init_self w, hl, isChain_snoc] at hch
        exact hc ⟨hch.2.1, hch.1⟩
    rw [himg]
    simp only [cnt]
    split_ifs with hc
    swap; · rfl
    rw [card_image_of_injective _ (fun v v' e => by
      have := congrArg Fin.init e; simpa [Fin.init_snoc] using this)]
    -- fiberwise count over the last entry
    have hmaps : ∀ v ∈ T, v (Fin.last n) ∈ univ.filter (fun γ : Traj k => (flips γ).Nonempty) := by
      intro v hv
      simp only [hT, mem_filter, mem_univ, true_and] at hv ⊢
      have := hv.1.1 (Fin.last n)
      exact Finset.card_pos.1 (by omega)
    rw [card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    rw [ih γ (F \ flips β)]
    split_ifs with hcg
    · congr 1
      ext v
      simp only [hT, chainsEnding, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h2, h1⟩; exact ⟨⟨h1, h2 ▸ hcg⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h2, h1⟩
    · symm
      rw [Finset.card_eq_zero]
      ext v
      simp only [hT, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨-, h⟩ e
      exact hcg (e ▸ h)


open Classical in
/-- The explicit set of chains of length `m` on `Fin (2m)`. -/
noncomputable def chains (m : ℕ) : Finset (Fin m → Traj (2 * m)) :=
  univ.filter (fun w => IsChain (univ : Finset (Fin (2 * m))) w)

theorem chainCount_eq_card (n : ℕ) : chainCount (n + 1) = (chains (n + 1)).card := by
  classical
  have hmaps : ∀ w ∈ chains (n + 1),
      w (Fin.last n) ∈ univ.filter (fun β : Traj (2 * (n + 1)) => (flips β).Nonempty) := by
    intro w hw
    simp only [chains, mem_filter, mem_univ, true_and] at hw ⊢
    have := hw.1 (Fin.last n)
    exact Finset.card_pos.1 (by omega)
  rw [card_eq_sum_card_fiberwise hmaps, chainCount]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [cnt_eq_card]
  congr 1
  ext w
  simp only [chains, chainsEnding, mem_filter, mem_univ, true_and]
  exact And.comm

/-- **Top coefficient as an explicit count.** -/
theorem pxp_top_coeff_chains (m : ℕ) (hm : 1 ≤ m) (P : Polynomial ℤ)
    (hP : PowerSeries.mk (fun n => M (2 * m) n) * (1 - X - X ^ 2) ^ (m + 1) = (P : PowerSeries ℤ)) :
    P.coeff (3 * m - 2) = (-1) ^ (m - 1) * ((chains m).card : ℤ) := by
  rw [pxp_top_coeff m hm P hP]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [chainCount_eq_card]

set_option maxRecDepth 100000 in
theorem chainCount_one : chainCount 1 = 2 := by decide

set_option maxRecDepth 100000 in
theorem chainCount_two : chainCount 2 = 4 := by decide

set_option maxRecDepth 100000 in
theorem chainCount_three : chainCount 3 = 36 := by decide

end APEX.PXP.TopCoefficient

