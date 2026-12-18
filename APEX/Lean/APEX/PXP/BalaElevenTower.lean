import APEX.PXP.BalaInertLift

namespace APEX.PXP.BalaExactPeriod
open ExactPeriod BalaDescentCuts

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 15000 in
theorem eleven_failed_seeds :
    (¬ Tail (oddResidue 11) 0 6) ∧ (¬ Tail (oddResidue 11) 0 10) ∧
    (¬ Tail (oddResidue 11) 0 15) ∧ (¬ Tail (oddResidue 121) 0 30) := by
  have E (j : ℕ) (hj : j < 16) := oddTable_correct 11 16 j (by decide) (by decide) hj
  have F (j : ℕ) (hj : j < 31) := oddTable_correct 121 31 j (by decide) (by decide) hj
  have e0 : (oddTable 11 16)[0]? = some 1 := by decide
  have e6 : (oddTable 11 16)[6]? = some 0 := by decide
  have e10 : (oddTable 11 16)[10]? = some 8 := by decide
  have e15 : (oddTable 11 16)[15]? = some 0 := by decide
  have f0 : (oddTable 121 31)[0]? = some 1 := by decide
  have f30 : (oddTable 121 31)[30]? = some 111 := by decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have H : oddResidue 11 6 = oddResidue 11 0 := h 0 (by decide)
    rw [← E 6 (by decide), ← E 0 (by decide), e6,e0] at H
    exact (by decide : (0 : ZMod 11) ≠ 1) H
  · have H : oddResidue 11 10 = oddResidue 11 0 := h 0 (by decide)
    rw [← E 10 (by decide), ← E 0 (by decide), e10,e0] at H
    exact (by decide : (8 : ZMod 11) ≠ 1) H
  · have H : oddResidue 11 15 = oddResidue 11 0 := h 0 (by decide)
    rw [← E 15 (by decide), ← E 0 (by decide), e15,e0] at H
    exact (by decide : (0 : ZMod 11) ≠ 1) H
  · have H : oddResidue 121 30 = oddResidue 121 0 := h 0 (by decide)
    rw [← F 30 (by decide), ← F 0 (by decide), f30,f0] at H
    exact (by decide : (111 : ZMod 121) ≠ 1) H

theorem eleven_base : leastPeriod 11 = 30 := by
  have hc : Nat.Coprime 2 11 := by decide
  have hT : Tail (oddResidue 11) 0 30 :=
    odd_prime_power_small_shift 11 0 (by decide) (by decide)
  have ht : 0 < (30 : ℕ) := by decide
  let k := exactPeriod (oddResidue 11) 0 30
  have hk : k ∣ 30 := (exactPeriod_dvd_iff hT ht).1 hT
  have hl := Nat.le_of_dvd ht hk
  have he : k = 30 := by
    have H : ∀ j : Fin 31, j.val ∣ 30 → j.val ∣ 6 ∨ j.val ∣ 10 ∨
        j.val ∣ 15 ∨ j.val = 30 := by decide
    rcases H ⟨k,by omega⟩ hk with h|h|h|h
    · exact (eleven_failed_seeds.1 ((exactPeriod_dvd_iff hT ht).2 h)).elim
    · exact (eleven_failed_seeds.2.1 ((exactPeriod_dvd_iff hT ht).2 h)).elim
    · exact (eleven_failed_seeds.2.2.1 ((exactPeriod_dvd_iff hT ht).2 h)).elim
    · exact h
  have hBig := oddResidue_tail 11 hc (by decide)
  have hB := ((mem_periods hBig (Nat.factorial_pos (11^2))).mp
      (exactPeriod_mem hBig (Nat.factorial_pos (11^2)))).2.2
  have h0 := tail_transfer hT ht hB
  have hDiv : k ∣ leastPeriod 11 := (exactPeriod_dvd_iff hT ht).1 h0
  rw [he] at hDiv
  exact Nat.dvd_antisymm (leastPeriod_dvd_tail (by decide : 11 ∣ 11) hc hc (by decide) hT) hDiv

theorem eleven_leastPeriod (s : ℕ) :
    leastPeriod (11^(s+1)) = 30*11^s := by
  cases s with
  | zero => simpa using eleven_base
  | succ s =>
    exact inert_period_lifts_from_square 11 s (by decide) (by decide)
      eleven_base eleven_failed_seeds.2.2.2

theorem eleven_permutation_classification (s S d : ℕ) (hd : 0 < d) :
    (∀ n ≥ S, (permutationCount (n+d) : ℤ) ≡
      (permutationCount n : ℤ) [ZMOD 11^(s+1)]) ↔
      leastPreperiod (11^(s+1)) ≤ S ∧ 30*11^s ∣ d := by
  rw [← eleven_leastPeriod s]
  exact odd_prime_power_classification 11 (s+1) (by decide) (by decide) S d hd

end APEX.PXP.BalaExactPeriod
