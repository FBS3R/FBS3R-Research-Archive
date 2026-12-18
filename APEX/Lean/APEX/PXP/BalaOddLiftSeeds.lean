import APEX.PXP.BalaSplitShift
import Mathlib.RingTheory.ZMod.UnitsCyclic

namespace APEX.PXP.BalaExactPeriod
open ExactPeriod

theorem odd_prime_first_lift {R : Type*} [CommSemiring R] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (x : R) (s : ℕ) :
    ∃ z, (1 + (p : R) * x) ^ (p ^ s) =
      1 + (p : R) ^ (s+1) * x + (p : R) ^ (s+2) * z := by
  have hd : (p : R) * p * p ∣ (p : R) ^ p := by
    rw [show (p : R) * p * p = (p : R)^3 by ring]
    exact pow_dvd_pow _ hp3
  obtain ⟨z,hz⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq hp
    (dvd_refl (p : R)) hd x s
  exact ⟨z, by rw [hz]; simp only [pow_succ]; ring⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 15000 in
theorem mod49_seeds : ¬ Tail (oddResidue 49) 0 12 ∧ ¬ Tail (oddResidue 49) 0 28 ∧
    ¬ Tail (oddResidue 49) 0 42 := by
  have E (j : ℕ) (hj : j < 43) := oddTable_correct 49 43 j (by decide) (by decide) hj
  have tab : (oddTable 49 43)[14]? = some 48 ∧ (oddTable 49 43)[2]? = some 20 ∧
      (oddTable 49 43)[28]? = some 10 ∧ (oddTable 49 43)[42]? = some 2 ∧
      (oddTable 49 43)[0]? = some 1 := by decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have H : oddResidue 49 14 = oddResidue 49 2 := h 2 (by decide)
    rw [← E 14 (by decide), ← E 2 (by decide), tab.1,tab.2.1] at H
    exact (by decide : (48 : ZMod 49) ≠ 20) H
  · have H : oddResidue 49 28 = oddResidue 49 0 := h 0 (by decide)
    rw [← E 28 (by decide), ← E 0 (by decide), tab.2.2.1,tab.2.2.2.2] at H
    exact (by decide : (10 : ZMod 49) ≠ 1) H
  · have H : oddResidue 49 42 = oddResidue 49 0 := h 0 (by decide)
    rw [← E 42 (by decide), ← E 0 (by decide), tab.2.2.2.1,tab.2.2.2.2] at H
    exact (by decide : (2 : ZMod 49) ≠ 1) H

theorem mod49_exact (S d : ℕ) :
    Tail (oddResidue 49) S d ↔ 84 ∣ d := by
  have hT : Tail (oddResidue 49) 0 84 := odd_prime_power_small_shift 7 1 (by decide) (by decide)
  have ht : 0 < (84 : ℕ) := by decide
  let k := exactPeriod (oddResidue 49) 0 84
  have hk : k ∣ 84 := (exactPeriod_dvd_iff hT ht).1 hT
  have hl := Nat.le_of_dvd ht hk
  have he : k = 84 := by
    have H : ∀ j : Fin 85, j.val ∣ 84 → j.val ∣ 12 ∨ j.val ∣ 28 ∨ j.val ∣ 42 ∨ j.val=84 := by decide
    rcases H ⟨k,by omega⟩ hk with h|h|h|h
    · exact (mod49_seeds.1 ((exactPeriod_dvd_iff hT ht).2 h)).elim
    · exact (mod49_seeds.2.1 ((exactPeriod_dvd_iff hT ht).2 h)).elim
    · exact (mod49_seeds.2.2 ((exactPeriod_dvd_iff hT ht).2 h)).elim
    · exact h
  constructor
  · intro h
    have H : k ∣ d := (exactPeriod_dvd_iff hT ht).1 (tail_transfer hT ht h)
    simpa [he] using H
  · rintro ⟨j,rfl⟩
    exact tail_mono (tail_mul hT j) (Nat.zero_le S)

theorem mod169_exact (S d : ℕ) :
    Tail (oddResidue 169) S d ↔ 39 ∣ d := by
  have hT : Tail (oddResidue 169) 0 39 := odd_prime_power_split_shift 13 1 (by decide) (by decide)
  have ht : 0 < (39 : ℕ) := by decide
  have E (j : ℕ) (hj : j < 14) := oddTable_correct 169 14 j (by decide) (by decide) hj
  have tab : (oddTable 169 14)[3]? = some 131 ∧ (oddTable 169 14)[13]? = some 45 ∧
      (oddTable 169 14)[0]? = some 1 := by decide
  have h3 : ¬ Tail (oddResidue 169) 0 3 := by
    intro h
    have H : oddResidue 169 3 = oddResidue 169 0 := h 0 (by decide)
    rw [← E 3 (by decide), ← E 0 (by decide),tab.1,tab.2.2] at H
    exact (by decide : (131 : ZMod 169) ≠ 1) H
  have h13 : ¬ Tail (oddResidue 169) 0 13 := by
    intro h
    have H : oddResidue 169 13 = oddResidue 169 0 := h 0 (by decide)
    rw [← E 13 (by decide), ← E 0 (by decide),tab.2.1,tab.2.2] at H
    exact (by decide : (45 : ZMod 169) ≠ 1) H
  let k := exactPeriod (oddResidue 169) 0 39
  have hk : k ∣ 39 := (exactPeriod_dvd_iff hT ht).1 hT
  have hl := Nat.le_of_dvd ht hk
  have he : k = 39 := by
    have H : ∀ j : Fin 40, j.val ∣ 39 → j.val ∣ 3 ∨ j.val ∣ 13 ∨ j.val=39 := by decide
    rcases H ⟨k,by omega⟩ hk with h|h|h
    · exact (h3 ((exactPeriod_dvd_iff hT ht).2 h)).elim
    · exact (h13 ((exactPeriod_dvd_iff hT ht).2 h)).elim
    · exact h
  constructor
  · intro h
    have H : k ∣ d := (exactPeriod_dvd_iff hT ht).1 (tail_transfer hT ht h)
    simpa [he] using H
  · rintro ⟨j,rfl⟩
    exact tail_mono (tail_mul hT j) (Nat.zero_le S)

#print axioms odd_prime_first_lift
#print axioms mod49_exact
#print axioms mod169_exact
end APEX.PXP.BalaExactPeriod
