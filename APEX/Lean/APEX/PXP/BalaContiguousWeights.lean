import APEX.PXP.BalaBlockWeights
import APEX.PXP.BalaDescentCuts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Fin.Basic

namespace APEX.PXP.BalaContiguousWeights
open Finset BalaSortedBlocks BalaDescentCuts

variable {b n : ℕ} (d : Fin b → ℕ) (h : ∑ i, d i = n+1)

def positions : (Σ i, Fin (d i)) ≃ Fin (n+1) :=
  finSigmaFinEquiv.trans (finCongr h)

/-- Edges which are not consecutive positions of a common block. -/
noncomputable def boundary : Finset (Fin n) := by
  classical
  exact univ.filter (fun j => ¬ ∃ (i : Fin b) (x y : Fin (d i)),
    positions d h ⟨i,x⟩ = j.castSucc ∧ positions d h ⟨i,y⟩ = j.succ)

theorem positions_val (i : Fin b) (x : Fin (d i)) :
    (positions d h ⟨i,x⟩).val =
      (∑ k : Fin i.val, d (Fin.castLE i.isLt.le k)) + x.val := by
  simp [positions]

theorem allowed_iff_sorted (σ : Equiv.Perm (Fin (n+1))) :
    descentSet σ ⊆ boundary d h ↔
      ∀ i, StrictMono (fun x => σ (positions d h ⟨i,x⟩)) := by
  classical
  constructor
  · intro hs i
    have hm (a : ℕ) (hd : d i = a) :
        StrictMono (fun x : Fin a => σ (positions d h ⟨i,Fin.cast hd.symm x⟩)) := by
      cases a with
      | zero => intro x; exact x.elim0
      | succ a =>
          apply Fin.strictMono_iff_lt_succ.mpr
          intro j
          let x := Fin.cast hd.symm j.castSucc
          let y := Fin.cast hd.symm j.succ
          have hxy : (positions d h ⟨i,y⟩).val = (positions d h ⟨i,x⟩).val + 1 := by
            simp [positions_val, x, y, Nat.add_assoc]
          let q : Fin n := ⟨(positions d h ⟨i,x⟩).val, by
            have hb := (positions d h ⟨i,y⟩).isLt
            omega⟩
          have hx : positions d h ⟨i,x⟩ = q.castSucc := Fin.ext rfl
          have hy : positions d h ⟨i,y⟩ = q.succ := Fin.ext hxy
          have hn : q ∉ boundary d h := by
            simp only [boundary, mem_filter, mem_univ, true_and, not_not]
            exact ⟨i,x,y,hx,hy⟩
          have hdq : q ∉ descentSet σ := fun hh => hn (hs hh)
          simp only [descentSet, mem_filter, mem_univ, true_and, not_lt] at hdq
          change σ (positions d h ⟨i,x⟩) < σ (positions d h ⟨i,y⟩)
          rw [hx,hy]
          exact hdq.lt_of_ne (fun h => by
            have H := congrArg Fin.val (σ.injective h)
            simp at H)
    simpa using hm (d i) rfl
  · intro hs j hj
    simp only [boundary, mem_filter, mem_univ, true_and]
    rintro ⟨i,x,y,hx,hy⟩
    have Hx := congrArg Fin.val hx
    have Hy := congrArg Fin.val hy
    simp only [positions_val, Fin.val_castSucc, Fin.val_succ] at Hx Hy
    have H := hs i (show x < y by change x.val < y.val; omega)
    change σ (positions d h ⟨i,x⟩) < σ (positions d h ⟨i,y⟩) at H
    rw [hx,hy] at H
    exact (not_lt_of_ge H.le) ((mem_filter.mp hj).2)

noncomputable def allowedEquiv :
    {σ : Equiv.Perm (Fin (n+1)) // descentSet σ ⊆ boundary d h} ≃
      SortedBlocks (α := Fin (n+1)) d where
  toFun e := ⟨(positions d h).trans e.val, (allowed_iff_sorted d h e.val).mp e.property⟩
  invFun e := ⟨(positions d h).symm.trans e.val, (allowed_iff_sorted d h _).mpr (by
    intro i
    simpa using e.property i)⟩
  left_inv e := Subtype.ext (Equiv.ext fun j => by simp)
  right_inv e := Subtype.ext (Equiv.ext fun j => by simp)

theorem contiguous_block_weight :
    (Nat.card {σ : Equiv.Perm (Fin (n+1)) // descentSet σ ⊆ boundary d h} : ℚ) /
      (n+1).factorial = (∏ i, ((d i).factorial : ℚ))⁻¹ := by
  rw [Nat.card_congr (allowedEquiv d h)]
  simpa using sorted_block_weight (α := Fin (n+1)) d (by simpa using h)

#print axioms allowed_iff_sorted
#print axioms contiguous_block_weight
end APEX.PXP.BalaContiguousWeights
