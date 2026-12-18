import Mathlib.Tactic.Ring
import APEX.PXP.BalaCutRealization
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Max

namespace APEX.PXP.BalaFirstCut
open Finset

/-- Decompose every finite set of cuts into the empty set or its first cut
and an arbitrary set strictly to the right of that cut. -/
theorem sum_powerset_first {α R : Type*} [LinearOrder α] [AddCommMonoid R]
    (s : Finset α) (f : Finset α → R) :
    (∑ t ∈ s.powerset, f t) = f ∅ +
      ∑ a ∈ s, ∑ t ∈ (s.filter (a < ·)).powerset, f (insert a t) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let a := s.min' h
      let rest := s.erase a
      have ha : a ∈ s := min'_mem s h
      have hs : insert a rest = s := insert_erase ha
      have hn : a ∉ rest := notMem_erase a s
      have hsub : rest ⊂ s := erase_ssubset ha
      have hfilter : s.filter (a < ·) = rest := by
        ext u
        exact ⟨fun hu => mem_erase.mpr ⟨(ne_of_gt (mem_filter.mp hu).2), (mem_filter.mp hu).1⟩,
          fun hu => mem_filter.mpr ⟨(mem_erase.mp hu).2,
            lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hu).2) (Ne.symm (mem_erase.mp hu).1)⟩⟩
      have hrest (u : α) (hu : u ∈ rest) : s.filter (u < ·) = rest.filter (u < ·) := by
        ext v
        simp only [mem_filter, rest, mem_erase]
        constructor
        · intro hv
          exact ⟨⟨fun hh => (not_lt_of_ge (min'_le _ _ (mem_erase.mp hu).2))
            (by simpa only [hh] using hv.2), hv.1⟩, hv.2⟩
        · exact fun hv => ⟨hv.1.2,hv.2⟩
      calc
        _ = (∑ t ∈ rest.powerset, f t) +
            ∑ t ∈ rest.powerset, f (insert a t) := by
          rw [← sum_powerset_insert hn f, hs]
        _ = (f ∅ + ∑ u ∈ rest, ∑ t ∈ (rest.filter (u < ·)).powerset, f (insert u t)) +
            ∑ t ∈ rest.powerset, f (insert a t) := by rw [ih _ hsub]
        _ = _ := by
          conv_rhs =>
            arg 2
            rw [← hs, sum_insert hn]
          rw [hs, hfilter, add_assoc, add_comm (∑ u ∈ rest, _)]
          congr 2
          exact sum_congr rfl fun u hu => by rw [hrest u hu]
    · simp [not_nonempty_iff_eq_empty.mp h]

#print axioms sum_powerset_first
end APEX.PXP.BalaFirstCut

namespace APEX.PXP.BalaFirstCut
open Finset

/-- An endpoint list with the initial and terminal positions retained. -/
noncomputable def pathEnd (a z : ℕ) (s : Finset ℕ) : Fin (s.card+1+1) → ℕ :=
  Fin.cons a (Fin.snoc (s.orderEmbOfFin rfl) z)

theorem insert_orderEmb (s : Finset ℕ) (b : ℕ) (hb : ∀ c ∈ s, b < c)
    (hc : (insert b s).card = s.card+1) :
    (⇑((insert b s).orderEmbOfFin hc)) = Fin.cons b (fun i => s.orderEmbOfFin rfl i) := by
  symm
  apply orderEmbOfFin_unique hc
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · exact mem_insert_of_mem (orderEmbOfFin_mem _ _ _)
  · exact Fin.strictMono_cons.mpr ⟨fun i => hb _ (orderEmbOfFin_mem _ _ _),
      (s.orderEmbOfFin rfl).strictMono⟩

theorem pathEnd_insert_succ (a z b : ℕ) (s : Finset ℕ) (hb : ∀ c ∈ s, b < c)
    (hc : (insert b s).card = s.card+1) (j : Fin (s.card+1+1)) :
    pathEnd a z (insert b s) (Fin.cast (by omega) j.succ) = pathEnd b z s j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · have H := congrFun (insert_orderEmb s b hb hc) (0 : Fin (s.card+1))
    have K : (insert b s).orderEmbOfFin rfl (Fin.cast hc.symm 0) = b := by
      calc
        (insert b s).orderEmbOfFin rfl (Fin.cast hc.symm 0) =
          (insert b s).orderEmbOfFin hc 0 := orderEmbOfFin_eq_orderEmbOfFin_iff.2 rfl
        _ = b := H
    have I : Fin.cast (by omega) (0 : Fin (s.card+1+1)).succ =
        (Fin.cast hc.symm 0).castSucc.succ := Fin.ext rfl
    rw [I]
    simpa only [pathEnd, Fin.cons_succ, Fin.cons_zero, Fin.snoc_castSucc] using K
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · have I : Fin.cast (by omega) (Fin.last s.card).succ.succ =
        (Fin.last (insert b s).card).succ := by
        apply Fin.ext
        simp [hc]
      rw [I]
      simp only [pathEnd, Fin.cons_succ, Fin.snoc_last]
    · have H := congrFun (insert_orderEmb s b hb hc) k.succ
      have K : (insert b s).orderEmbOfFin rfl (Fin.cast hc.symm k.succ) =
          s.orderEmbOfFin rfl k := by
        calc
          (insert b s).orderEmbOfFin rfl (Fin.cast hc.symm k.succ) =
            (insert b s).orderEmbOfFin hc k.succ := orderEmbOfFin_eq_orderEmbOfFin_iff.2 rfl
          _ = s.orderEmbOfFin rfl k := H
      have I : Fin.cast (by omega) k.castSucc.succ.succ =
          (Fin.cast hc.symm k.succ).castSucc.succ := Fin.ext rfl
      rw [I]
      simpa only [pathEnd, Fin.cons_succ, Fin.snoc_castSucc] using K

#print axioms pathEnd_insert_succ

noncomputable def pathWeight (a z : ℕ) (s : Finset ℕ) : ℚ :=
  ∏ i : Fin (s.card+1), (((pathEnd a z s i.succ - pathEnd a z s i.castSucc).factorial : ℚ))⁻¹

theorem pathWeight_empty (a z : ℕ) :
    pathWeight a z ∅ = (((z-a).factorial : ℚ))⁻¹ := by
  change (∏ i : Fin 1, (((pathEnd a z ∅ i.succ - pathEnd a z ∅ i.castSucc).factorial : ℚ))⁻¹) = _
  rw [Fin.prod_univ_one]
  change (((@Fin.snoc 0 (fun _ => ℕ) (fun i => (∅ : Finset ℕ).orderEmbOfFin rfl i) z (Fin.last 0) - a).factorial : ℚ))⁻¹ = _
  rw [Fin.snoc_last]

theorem pathWeight_insert (a z b : ℕ) (s : Finset ℕ) (hb : ∀ c ∈ s, b < c) :
    pathWeight a z (insert b s) = ((((b-a).factorial : ℚ))⁻¹) * pathWeight b z s := by
  have hn : b ∉ s := fun h => (lt_irrefl b) (hb b h)
  have hc := card_insert_of_notMem hn
  let f (i : Fin ((insert b s).card+1)) :=
    (((pathEnd a z (insert b s) i.succ - pathEnd a z (insert b s) i.castSucc).factorial : ℚ))⁻¹
  let c : Fin (s.card+1+1) ≃ Fin ((insert b s).card+1) := finCongr (by omega)
  change (∏ i, f i) = _
  rw [← Fintype.prod_equiv c (fun i => f (c i)) f (fun _ => rfl), Fin.prod_univ_succ]
  have h0 : f (c 0) = (((b-a).factorial : ℚ))⁻¹ := by
    have H := pathEnd_insert_succ a z b s hb hc (0 : Fin (s.card+1+1))
    have HH : (c 0).succ = Fin.cast (by omega) (0 : Fin (s.card+1+1)).succ := Fin.ext rfl
    change (((pathEnd a z (insert b s) (c 0).succ - a).factorial : ℚ))⁻¹ = _
    rw [HH,H]
    rfl
  rw [h0]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have H := pathEnd_insert_succ a z b s hb hc i.succ
  have K := pathEnd_insert_succ a z b s hb hc i.castSucc
  have HH : (c i.succ).succ = Fin.cast (by omega) i.succ.succ := Fin.ext rfl
  have KK : (c i.succ).castSucc = Fin.cast (by omega) i.castSucc.succ := Fin.ext rfl
  simp only [f, HH, KK, H, K]

noncomputable def pathSum (a z : ℕ) (s : Finset ℕ) : ℚ :=
  ∑ t ∈ s.powerset, (-1 : ℚ)^t.card * pathWeight a z t

/-- The signed factorial paths satisfy a first-cut recursion for any finite
set of legal positions. No periodicity or particular residue is assumed. -/
theorem pathSum_first (a z : ℕ) (s : Finset ℕ) :
    pathSum a z s = (((z-a).factorial : ℚ))⁻¹ -
      ∑ b ∈ s, (((b-a).factorial : ℚ))⁻¹ * pathSum b z (s.filter (b < ·)) := by
  unfold pathSum
  rw [sum_powerset_first]
  simp only [card_empty, pow_zero, one_mul, pathWeight_empty, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hb (x : ℕ) (hx : x ∈ t) : b < x := (mem_filter.mp ((mem_powerset.mp ht) hx)).2
  rw [pathWeight_insert a z b t hb, card_insert_of_notMem (fun h => (lt_irrefl b) (hb b h)), pow_succ]
  ring

#print axioms pathWeight_insert
#print axioms pathSum_first
end APEX.PXP.BalaFirstCut
