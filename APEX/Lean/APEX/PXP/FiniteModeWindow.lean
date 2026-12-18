import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace APEX.PXP.FiniteModeWindow
open Finset
variable {R I : Type*} [CommRing R]

def modes (s : Finset I) (w b : I → R) (n : ℕ) : R :=
  ∑ i ∈ s, w i * b i ^ n

/-- A sum of k exponential modes over any commutative ring is zero on a
whole tail if it is zero at the first k indices. Repeated modes, nonunits
and zero divisors are allowed; no division or Vandermonde inverse is used. -/
theorem modes_zero_tail (s : Finset I) (w b : I → R) (N : ℕ)
    (h : ∀ j < s.card, modes s w b (N+j) = 0) :
    ∀ n ≥ N, modes s w b n = 0 := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp [modes]
  | insert a s ha ih =>
    let v (i : I) := w i * (b i - b a)
    have D (n : ℕ) : modes (insert a s) w b (n+1) -
        b a*modes (insert a s) w b n = modes s v b n := by
      simp only [modes, sum_insert ha, mul_add, pow_succ]
      simp only [mul_sum]
      have HS : (∑ i ∈ s, (w i * (b i ^ n * b i) - b a * (w i * b i ^ n))) =
          ∑ i ∈ s, v i * b i ^ n := by
        apply sum_congr rfl
        intro i _
        dsimp [v]
        ring
      rw [← HS]
      rw [sum_sub_distrib]
      ring
    have H (j : ℕ) (hj : j < s.card) : modes s v b (N+j) = 0 := by
      rw [← D, Nat.add_assoc, h (j+1) (by rwa [card_insert_of_notMem ha, Nat.add_lt_add_iff_right]),
        h j (by rw [card_insert_of_notMem ha]; omega), mul_zero, sub_zero]
    have K := ih v H
    intro n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    induction j with
    | zero => exact h 0 (by rw [card_insert_of_notMem ha]; omega)
    | succ j ihj =>
      have Q := D (N+j)
      rw [K _ (by omega), ihj (by omega), mul_zero, sub_zero] at Q
      exact Q

theorem mode_shift_iff (s : Finset I) (w b : I → R) (N d : ℕ) :
    (∀ n ≥ N, modes s w b (n+d) = modes s w b n) ↔
      ∀ j < s.card, modes s w b (N+j+d) = modes s w b (N+j) := by
  let v (i : I) := w i * (b i ^ d - 1)
  have D (n : ℕ) : modes s w b (n+d) - modes s w b n = modes s v b n := by
    unfold modes
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [pow_add,v]
    ring
  constructor
  · intro h j _
    exact h _ (by omega)
  · intro h n hn
    apply sub_eq_zero.mp
    rw [D]
    apply modes_zero_tail s v b N _ n hn
    intro j hj
    rw [← D, h j hj, sub_self]

#print axioms mode_shift_iff
end APEX.PXP.FiniteModeWindow
