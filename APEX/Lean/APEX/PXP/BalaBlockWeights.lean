import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Order
import APEX.PXP.BalaSortedBlocks
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm

namespace APEX.PXP.BalaSortedBlocks
open Finset
open scoped BigOperators

variable {α ι : Type*} [Fintype α] [LinearOrder α] [DecidableEq ι]

noncomputable def arbitraryFiber (d : ι → ℕ) (e : (Σ i, Fin (d i)) ≃ α) (i : ι) :
    Fin (d i) ≃ fiber (fun x => (e.symm x).1) i := by
  refine Equiv.ofBijective (fun j => ⟨e ⟨i,j⟩, by simp⟩) ⟨?_,?_⟩
  · intro j k h
    simpa using e.injective (congrArg Subtype.val h)
  · intro x
    have h := (mem_fiber _ _ _).mp x.property
    cases hj : e.symm x.val with
    | mk b j =>
      rw [hj] at h
      change b = i at h
      subst b
      exact ⟨j, Subtype.ext ((congrArg e hj).symm.trans (e.apply_symm_apply _))⟩

noncomputable def arbitraryLabels (d : ι → ℕ) (e : (Σ i, Fin (d i)) ≃ α) :
    BlockLabels (α := α) d :=
  ⟨fun x => (e.symm x).1, fun i => by
    rw [← Fintype.card_coe, ← Fintype.card_congr (arbitraryFiber d e i), Fintype.card_fin]⟩

noncomputable def assemble (d : ι → ℕ) (f : BlockLabels (α := α) d)
    (p : ∀ i, Equiv.Perm (Fin (d i))) : (Σ i, Fin (d i)) ≃ α :=
  (Equiv.sigmaCongrRight p).trans (fromLabels d f).val

noncomputable def disassemble (d : ι → ℕ) (e : (Σ i, Fin (d i)) ≃ α) :
    BlockLabels (α := α) d × (∀ i, Equiv.Perm (Fin (d i))) :=
  ⟨arbitraryLabels d e, fun i => (arbitraryFiber d e i).trans
    ((fiber (arbitraryLabels d e).val i).orderIsoOfFin
      ((arbitraryLabels d e).property i)).toEquiv.symm⟩

theorem assemble_disassemble (d : ι → ℕ) (e : (Σ i, Fin (d i)) ≃ α) :
    assemble d (disassemble d e).1 (disassemble d e).2 = e := by
  ext ⟨i,j⟩
  let f := arbitraryLabels d e
  let t := (fiber f.val i).orderIsoOfFin (f.property i)
  change (t (t.symm (arbitraryFiber d e i j))).val = e ⟨i,j⟩
  exact congrArg Subtype.val (t.apply_symm_apply (arbitraryFiber d e i j))

theorem labels_assemble (d : ι → ℕ) (f : BlockLabels (α := α) d)
    (p : ∀ i, Equiv.Perm (Fin (d i))) :
    arbitraryLabels d (assemble d f p) = f := by
  apply Subtype.ext
  funext x
  rfl

noncomputable def blockWeightEquiv (d : ι → ℕ) :
    ((Σ i, Fin (d i)) ≃ α) ≃
      BlockLabels (α := α) d × (∀ i, Equiv.Perm (Fin (d i))) :=
  Equiv.ofBijective (disassemble d) ⟨by
    intro e g h
    rw [← assemble_disassemble d e, ← assemble_disassemble d g, h], by
    rintro ⟨f,p⟩
    let e := assemble d f p
    have hf : (disassemble d e).1 = f := labels_assemble d f p
    have h : assemble d f (disassemble d e).2 = assemble d f p := by
      conv_lhs => rw [← hf]
      exact assemble_disassemble d e
    refine ⟨e, Prod.ext hf ?_⟩
    funext i
    apply Equiv.ext
    intro j
    have hj := (fromLabels d f).val.injective (Equiv.congr_fun h ⟨i,j⟩)
    simpa [assemble] using hj⟩

section Cardinality
variable [Fintype ι]

noncomputable instance (d : ι → ℕ) : Fintype (BlockLabels (α := α) d) :=
  Fintype.ofFinite {f : α → ι // ∀ i, (fiber f i).card = d i}

/-- Ordering each fiber introduces exactly its own factorial factor. -/
theorem block_weight_factorial (d : ι → ℕ) (h : ∑ i, d i = Fintype.card α) :
    Fintype.card (BlockLabels (α := α) d) * (∏ i, (d i).factorial) =
      (Fintype.card α).factorial := by
  classical
  have he : Fintype.card (Σ i, Fin (d i)) = Fintype.card α := by
    simpa [Fintype.card_sigma] using h
  let e := Fintype.equivOfCardEq he
  have H := Fintype.card_congr (blockWeightEquiv (α := α) d)
  rw [Fintype.card_prod, Fintype.card_pi] at H
  simp only [Fintype.card_perm, Fintype.card_fin] at H
  rw [← H, Fintype.card_congr (Equiv.equivCongr e (Equiv.refl α)), Fintype.card_perm]

theorem sorted_block_weight (d : ι → ℕ) (h : ∑ i, d i = Fintype.card α) :
    (Nat.card (SortedBlocks (α := α) d) : ℚ) / (Fintype.card α).factorial =
      (∏ i, ((d i).factorial : ℚ))⁻¹ := by
  classical
  rw [Nat.card_congr (sortedBlockEquiv d), Nat.card_eq_fintype_card]
  have w := block_weight_factorial (α := α) d h
  have wq : (Fintype.card (BlockLabels (α := α) d) : ℚ) *
      (∏ i, ((d i).factorial : ℚ)) = ((Fintype.card α).factorial : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_prod] using congrArg (fun n : ℕ => (n : ℚ)) w
  rw [← wq]
  have hz : (Fintype.card (BlockLabels (α := α) d) : ℚ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at wq
    have H : ((Fintype.card α).factorial : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (Fintype.card α)
    exact H wq.symm
  rw [← one_div, mul_comm _ (∏ i, ((d i).factorial : ℚ))]
  simpa only [one_mul] using (mul_div_mul_right (1 : ℚ) (∏ i, ((d i).factorial : ℚ)) hz)

#print axioms sorted_block_weight
#print axioms block_weight_factorial
end Cardinality

#print axioms blockWeightEquiv
end APEX.PXP.BalaSortedBlocks
