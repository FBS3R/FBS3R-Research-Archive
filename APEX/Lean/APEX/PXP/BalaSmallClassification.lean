import APEX.PXP.BalaSharpLift

namespace APEX.PXP.BalaExactPeriod
open ExactPeriod Finset BalaDescentCuts

def oddSmallBound (p s : ℕ) : ℕ := ((p^2-1)/4)*p^s

theorem oddSmallBound_pos (p s : ℕ) (hp : p.Prime) (h₂ : p ≠ 2) :
    0 < oddSmallBound p s := by
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two h₂
  have hp₃ : 3 ≤ p := by have := hp.two_le; omega
  have H := Nat.pow_le_pow_left hp₃ 2
  apply Nat.mul_pos
  · have H' : 9 ≤ p^2 := H
    exact Nat.div_pos (by omega) (by decide)
  · exact pow_pos hp.pos _

def oddSmallPeriod (p s : ℕ) : ℕ :=
  exactPeriod (oddResidue (p^(s+1))) ((s+1)/4) (oddSmallBound p s)

def oddSmallPreperiod (p s : ℕ) : ℕ :=
  exactPreperiod (oddResidue (p^(s+1))) ((s+1)/4) (oddSmallBound p s)

theorem odd_small_classification (p s S d : ℕ) (hp : p.Prime) (h₂ : p ≠ 2)
    (hd : 0 < d) :
    (∀ n ≥ S, (permutationCount (n+d) : ℤ) ≡ (permutationCount n : ℤ) [ZMOD p^(s+1)]) ↔
      oddSmallPreperiod p s ≤ S ∧ oddSmallPeriod p s ∣ d := by
  have H := exact_classification (S := S) (odd_prime_power_small_shift p s hp h₂)
    (oddSmallBound_pos p s hp h₂) hd
  have E (j k : ℕ) :
      ((permutationCount j : ℤ) ≡ (permutationCount k : ℤ) [ZMOD p^(s+1)]) ↔
      oddResidue (p^(s+1)) j = oddResidue (p^(s+1)) k := by
    rw [← Nat.cast_pow (α := ℤ)]
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast,
      oddResidue_count _ (prime_pow_coprime_two p (s+1) hp h₂),
      oddResidue_count _ (prime_pow_coprime_two p (s+1) hp h₂)]
  exact (forall_congr' fun n => forall_congr' fun _ => E (n+d) n).trans H

theorem odd_small_exact_bounds (p s : ℕ) (hp : p.Prime) (h₂ : p ≠ 2) :
    oddSmallPreperiod p s ≤ (s+1)/4 ∧ oddSmallPeriod p s ∣ oddSmallBound p s := by
  have H := odd_prime_power_small_shift p s hp h₂
  exact ⟨(exactPreperiod_le_iff H).2 H, (exactPeriod_dvd_iff H (oddSmallBound_pos p s hp h₂)).1 H⟩

theorem odd_small_pure_iff (p s : ℕ) (hp : p.Prime) (h₂ : p ≠ 2) :
    (∃ d > 0, Tail (oddResidue (p^(s+1))) 0 d) ↔
    ∀ n < (s+1)/4, oddResidue (p^(s+1)) (n+oddSmallBound p s) =
      oddResidue (p^(s+1)) n := by
  have hT := odd_prime_power_small_shift p s hp h₂
  have ht := oddSmallBound_pos p s hp h₂
  constructor
  · rintro ⟨d,hd,H⟩ n _
    exact tail_transfer H hd hT n (Nat.zero_le n)
  · intro H
    refine ⟨oddSmallBound p s,ht,fun n _ => ?_⟩
    by_cases h : n < (s+1)/4
    · exact H n h
    · exact hT n (by omega)

#print axioms odd_small_classification
#print axioms odd_small_exact_bounds
#print axioms odd_small_pure_iff
end APEX.PXP.BalaExactPeriod
