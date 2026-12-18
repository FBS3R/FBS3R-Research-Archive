import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.LinearCombination

namespace APEX.PXP.BalaDescentCuts

open Finset
open scoped BigOperators

private theorem mem_inf_sets {α β : Type*} [Fintype α] [DecidableEq α]
    (t : Finset β) (S : β → Finset α) (x : α) :
    x ∈ t.inf S ↔ ∀ i ∈ t, x ∈ S i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.inf_insert, ih]

/-- Boolean-lattice inversion for exact finite feature sets, in the omitted-cut
convention. It applies to every finite permutation descent pattern. -/
theorem exact_card_cut_sum {α β : Type*} [Fintype α] [DecidableEq β]
    (desc : α → Finset β) (D : Finset β) :
    ((univ.filter (fun x => desc x = D)).card : ℤ) =
      ∑ t ∈ D.powerset, (-1 : ℤ)^t.card *
        ((univ.filter (fun x => desc x ⊆ D \ t)).card : ℤ) := by
  classical
  let S : β → Finset α := fun j => univ.filter (fun x => j ∉ desc x)
  let f : α → ℤ := fun x => if desc x ⊆ D then 1 else 0
  have fall (u : Finset α) : ∑ x ∈ u, f x = ((u.filter (fun x => desc x ⊆ D)).card : ℤ) := by
    simp [f]
  have hl : (D.inf (fun j => (S j)ᶜ)).filter (fun x => desc x ⊆ D) =
      univ.filter (fun x => desc x = D) := by
    ext x
    simp only [mem_filter, mem_inf_sets, mem_compl, S, mem_univ, true_and, not_not]
    exact ⟨fun h => Subset.antisymm h.2 h.1, fun h => ⟨h.ge,h.le⟩⟩
  have hr (t : Finset β) : (t.inf S).filter (fun x => desc x ⊆ D) =
      univ.filter (fun x => desc x ⊆ D \ t) := by
    ext x
    simp only [mem_filter, mem_inf_sets, S, mem_univ, true_and]
    constructor
    · intro h j hj
      exact mem_sdiff.mpr ⟨h.2 hj, fun hmem => h.1 _ hmem hj⟩
    · intro h
      exact ⟨fun j ht hx => (mem_sdiff.mp (h hx)).2 ht,
        fun _ hx => (mem_sdiff.mp (h hx)).1⟩
  have H := inclusion_exclusion_sum_inf_compl D S f
  simp only [fall, hl, hr, zsmul_eq_mul] at H
  exact H

/-- Position j is zero-based: compare the entries at j and j+1. -/
def descentSet {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : Finset (Fin n) :=
  univ.filter (fun j => σ j.succ < σ j.castSucc)

/-- The UUDD...UU convention: down edges have zero-based residues 2 and 3. -/
def balaCuts (n : ℕ) : Finset (Fin (4*n+2)) :=
  univ.filter (fun j => j.val % 4 = 2 ∨ j.val % 4 = 3)

def permutationCount (n : ℕ) : ℕ :=
  (univ.filter (fun σ : Equiv.Perm (Fin (4*n+2+1)) => descentSet σ = balaCuts n)).card

theorem bala_cut_sum (n : ℕ) :
    (permutationCount n : ℤ) =
      ∑ t ∈ (balaCuts n).powerset, (-1 : ℤ)^t.card *
        ((univ.filter (fun σ : Equiv.Perm (Fin (4*n+2+1)) =>
          descentSet σ ⊆ balaCuts n \ t)).card : ℤ) :=
  exact_card_cut_sum descentSet (balaCuts n)

/-- Generic algebraic elimination of a two-residue signed-cut recursion. -/
theorem signed_path_elimination {R : Type*} [CommRing R] (A B C x y : R)
    (hx : x = B - A*x - B*y) (hy : y = A - C*x - A*y) :
    x * ((1+A)^2-B*C) = B := by
  linear_combination (1+A)*hx - B*hy

#print axioms exact_card_cut_sum
#print axioms bala_cut_sum
#print axioms signed_path_elimination

end APEX.PXP.BalaDescentCuts
