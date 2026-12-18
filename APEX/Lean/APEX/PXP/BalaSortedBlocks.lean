import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.WellFounded

namespace APEX.PXP.BalaSortedBlocks
open Finset

variable {α ι : Type*} [Fintype α] [LinearOrder α] [DecidableEq ι]

def fiber (f : α → ι) (i : ι) : Finset α := univ.filter (fun x => f x = i)

omit [LinearOrder α] in
@[simp] theorem mem_fiber (f : α → ι) (i : ι) (x : α) : x ∈ fiber f i ↔ f x = i := by
  simp [fiber]

def SortedBlocks (d : ι → ℕ) :=
  {e : (Σ i, Fin (d i)) ≃ α // ∀ i, StrictMono (fun j => e ⟨i,j⟩)}

def BlockLabels (d : ι → ℕ) :=
  {f : α → ι // ∀ i, (fiber f i).card = d i}

noncomputable def labelFiberEquiv (d : ι → ℕ) (e : SortedBlocks (α := α) d) (i : ι) :
    Fin (d i) ≃ fiber (fun x => (e.val.symm x).1) i := by
  refine Equiv.ofBijective (fun j => ⟨e.val ⟨i,j⟩, by simp⟩) ⟨?_,?_⟩
  · intro j k h
    have H := e.val.injective (congrArg Subtype.val h)
    simpa using H
  · intro x
    have h := (mem_fiber _ _ _).mp x.property
    cases hj : e.val.symm x.val with
    | mk b j =>
      rw [hj] at h
      change b = i at h
      subst b
      refine ⟨j, Subtype.ext ?_⟩
      change e.val ⟨i,j⟩ = x.val
      exact (congrArg e.val hj).symm.trans (e.val.apply_symm_apply _)

noncomputable def toLabels (d : ι → ℕ) (e : SortedBlocks (α := α) d) : BlockLabels (α := α) d :=
  ⟨fun x => (e.val.symm x).1, fun i => by
    rw [← Fintype.card_coe]
    rw [← Fintype.card_congr (labelFiberEquiv d e i), Fintype.card_fin]⟩

noncomputable def fromLabels (d : ι → ℕ) (f : BlockLabels (α := α) d) :
    SortedBlocks (α := α) d := by
  let t (i : ι) := (fiber f.val i).orderIsoOfFin (f.property i)
  let eq (i : ι) : fiber f.val i ≃ {x // f.val x = i} :=
    Equiv.subtypeEquivRight (mem_fiber f.val i)
  refine ⟨(Equiv.sigmaCongrRight (fun i => (t i).toEquiv.trans (eq i))).trans
    (Equiv.sigmaFiberEquiv f.val), ?_⟩
  intro i j k hjk
  change (t i j).val < (t i k).val
  exact (t i).strictMono hjk

/-- Each ordered partition of the values has exactly one permutation whose
specified blocks are increasing. Blocks are allowed to be empty. -/
noncomputable def sortedBlockEquiv (d : ι → ℕ) :
    SortedBlocks (α := α) d ≃ BlockLabels (α := α) d where
  toFun := toLabels d
  invFun := fromLabels d
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨i,j⟩ := x
    have h (e' : SortedBlocks (α := α) d) :
        Set.range (fun j => e'.val ⟨i,j⟩) =
          {x | (e'.val.symm x).1 = i} := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩; simp
      · intro hx
        have hf := (labelFiberEquiv d e' i).surjective
          ⟨x, (mem_fiber _ _ _).2 hx⟩
        obtain ⟨q,hq⟩ := hf
        exact ⟨q, congrArg Subtype.val hq⟩
    have Hrange : Set.range (fun k => (fromLabels d (toLabels d e)).val ⟨i,k⟩) =
        Set.range (fun k => e.val ⟨i,k⟩) := by
      rw [h,h]
      rfl
    exact congrFun (StrictMono.range_inj_of_wellFoundedLT ((fromLabels d (toLabels d e)).property i)
      (e.property i) |>.mp Hrange) j
  right_inv f := by
    apply Subtype.ext
    funext x
    rfl

#print axioms sortedBlockEquiv
end APEX.PXP.BalaSortedBlocks
