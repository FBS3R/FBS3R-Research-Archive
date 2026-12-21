import APEX.PXP.ExactPeriod
import APEX.PXP.BalaCombinatorialBridge

namespace APEX.PXP.BalaExactPeriod
open Finset ExactPeriod BalaDescentCuts BalaFirstCut BalaGaussianModes

/-- Computes residues by the certified recurrence, without enumerating
permutations or dividing by a factorial in the residue ring. -/
def oddResidue (m : ℕ) (n : ℕ) : ZMod m :=
  ((2 : ZMod m)⁻¹) * (2 - ∑ k : Fin n,
    ((4*n+3).choose (4*k.val+3) : ZMod m) * (-4)^(n-k.val) * oddResidue m k.val)
termination_by n
decreasing_by exact k.isLt

theorem oddResidue_eq (m : ℕ) (hm : Nat.Coprime 2 m) (n : ℕ) :
    oddResidue m n = (balaCoeff n : ZMod m) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [oddResidue]
    have H := congrArg (Int.castRingHom (ZMod m)) (balaCoeff_rec n)
    change ((2 * balaCoeff n + ∑ k ∈ range n, ((4*n+3).choose (4*k+3) : ℤ) *
      (-4)^(n-k) * balaCoeff k : ℤ) : ZMod m) = ((2 : ℤ) : ZMod m) at H
    push_cast at H
    rw [← Fin.sum_univ_eq_sum_range] at H
    have H' : (2 : ZMod m) - (∑ k : Fin n,
        ((4*n+3).choose (4*k.val+3) : ZMod m) * (-4)^(n-k.val) * oddResidue m k.val) =
        2*(balaCoeff n : ZMod m) := by
      simp only [ih _ (Fin.isLt _)]
      linear_combination -H
    rw [H', ← mul_assoc, mul_comm ((2 : ZMod m)⁻¹) 2]
    have hi := ZMod.coe_mul_inv_eq_one 2 hm
    simpa using congrArg (· * (balaCoeff n : ZMod m)) hi

theorem oddResidue_count (m : ℕ) (hm : Nat.Coprime 2 m) (n : ℕ) :
    oddResidue m n = (permutationCount n : ZMod m) := by
  rw [oddResidue_eq m hm, balaCoeff_eq_permutationCount, Int.cast_natCast]

def baseCutoff (m : ℕ) : ℕ := m^2/4
def baseShift (m : ℕ) : ℕ := (m^2).factorial

theorem oddResidue_tail (m : ℕ) (hm : Nat.Coprime 2 m) (hpos : 0 < m) :
    Tail (oddResidue m) (baseCutoff m) (baseShift m) := by
  intro n hn
  rw [oddResidue_eq m hm, oddResidue_eq m hm]
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  apply BalaUniversalPeriod.bala_all_moduli m hpos
  unfold baseCutoff at hn
  omega

def leastPeriod (m : ℕ) : ℕ := exactPeriod (oddResidue m) (baseCutoff m) (baseShift m)
def leastPreperiod (m : ℕ) : ℕ := exactPreperiod (oddResidue m) (baseCutoff m) (baseShift m)

theorem odd_modulus_classification (m : ℕ) (hm : Nat.Coprime 2 m) (hpos : 0 < m)
    (S d : ℕ) (hd : 0 < d) :
    (∀ n ≥ S, (permutationCount (n+d) : ℤ) ≡ (permutationCount n : ℤ) [ZMOD m]) ↔
      leastPreperiod m ≤ S ∧ leastPeriod m ∣ d := by
  have H := exact_classification (S := S) (oddResidue_tail m hm hpos) (Nat.factorial_pos _) hd
  simpa only [Tail, oddResidue_eq m hm, ZMod.intCast_eq_intCast_iff,
    balaCoeff_eq_permutationCount, leastPreperiod, leastPeriod] using H

theorem prime_pow_coprime_two (p r : ℕ) (hp : p.Prime) (h₂ : p ≠ 2) :
    Nat.Coprime 2 (p^r) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro H
  rcases (Nat.dvd_prime Nat.prime_two).mp H with H1 | H2
  · exact hp.ne_one H1
  · exact h₂ H2

theorem odd_prime_power_classification (p r : ℕ) (hp : p.Prime) (h₂ : p ≠ 2)
    (S d : ℕ) (hd : 0 < d) :
    (∀ n ≥ S, (permutationCount (n+d) : ℤ) ≡
      (permutationCount n : ℤ) [ZMOD p^r]) ↔
      leastPreperiod (p^r) ≤ S ∧ leastPeriod (p^r) ∣ d :=
  odd_modulus_classification (p^r) (prime_pow_coprime_two p r hp h₂) (pow_pos hp.pos _) S d hd

#print axioms oddResidue_count
#print axioms odd_prime_power_classification

theorem leastPeriod_positive (m : ℕ) (hm : Nat.Coprime 2 m) (hpos : 0 < m) :
    0 < leastPeriod m :=
  ((mem_periods (oddResidue_tail m hm hpos) (Nat.factorial_pos _)).1
    (exactPeriod_mem (oddResidue_tail m hm hpos) (Nat.factorial_pos _))).2.1

theorem leastPreperiod_bound (m : ℕ) (hm : Nat.Coprime 2 m) (hpos : 0 < m) :
    leastPreperiod m ≤ baseCutoff m :=
  (exactPreperiod_le_iff (oddResidue_tail m hm hpos)).2 (oddResidue_tail m hm hpos)

/-- Pure periodicity is exactly the absence of a mismatching pre-tail index. -/
theorem pure_periodicity_iff (m : ℕ) (hm : Nat.Coprime 2 m) (hpos : 0 < m) :
    (∃ d > 0, ∀ n : ℕ, (permutationCount (n+d) : ℤ) ≡
      (permutationCount n : ℤ) [ZMOD m]) ↔
      ∀ n < baseCutoff m, oddResidue m (n+baseShift m) = oddResidue m n := by
  constructor
  · rintro ⟨d,hd,H⟩
    have H₀ := (odd_modulus_classification m hm hpos 0 d hd).1 (fun n _ => H n)
    have H₁ := (exactPreperiod_le_iff (oddResidue_tail m hm hpos)).1 H₀.1
    exact fun n _ => H₁ n (Nat.zero_le _)
  · intro H
    refine ⟨baseShift m, Nat.factorial_pos _, fun n => ?_⟩
    apply (ZMod.intCast_eq_intCast_iff _ _ _).1
    simp only [Int.cast_natCast, ← oddResidue_count m hm]
    by_cases h : n < baseCutoff m
    · exact H n h
    · exact oddResidue_tail m hm hpos n (by omega)

#print axioms pure_periodicity_iff

/-- The factor 2^r is purely periodic, so it never lengthens the preperiod.
Its only effect is to take the lcm with its own least period. -/
theorem mixed_modulus_classification (r m S d : ℕ) (hm : Nat.Coprime 2 m)
    (hpos : 0 < m) (hd : 0 < d) :
    (∀ n ≥ S, (permutationCount (n+d) : ℤ) ≡
      (permutationCount n : ℤ) [ZMOD (2:ℕ)^r*m]) ↔
      leastPreperiod m ≤ S ∧ Nat.lcm (2^(r-1)) (leastPeriod m) ∣ d := by
  have hc : Nat.Coprime ((2:ℕ)^r) m := hm.pow_left r
  have H (n : ℕ) : ((permutationCount (n+d) : ℤ) ≡
      (permutationCount n : ℤ) [ZMOD (2:ℕ)^r*m]) ↔
      (2^(r-1) ∣ d) ∧ ((permutationCount (n+d) : ℤ) ≡
        (permutationCount n : ℤ) [ZMOD m]) := by
    rw [← Int.modEq_and_modEq_iff_modEq_mul (m := ((2:ℕ)^r : ℤ))
      (n := (m : ℤ)) (by simpa using hc), permutationCount_power_two]
  constructor
  · intro h
    have H₀ := (H S).1 (h S le_rfl)
    have H₁ := (odd_modulus_classification m hm hpos S d hd).1
      (fun i hi => ((H i).1 (h i hi)).2)
    exact ⟨H₁.1,Nat.lcm_dvd H₀.1 H₁.2⟩
  · rintro ⟨hs,hdiv⟩ n hn
    have HA := (Nat.dvd_lcm_left (2^(r-1)) (leastPeriod m)).trans hdiv
    have HB := (Nat.dvd_lcm_right (2^(r-1)) (leastPeriod m)).trans hdiv
    exact (H n).2 ⟨HA,(odd_modulus_classification m hm hpos S d hd).2 ⟨hs,HB⟩ n hn⟩

#print axioms mixed_modulus_classification

theorem coprime_odd_product_classification (a b S d : ℕ)
    (hab : Nat.Coprime a b) (ha : Nat.Coprime 2 a) (hb : Nat.Coprime 2 b)
    (ha' : 0 < a) (hb' : 0 < b) (hd : 0 < d) :
    (∀ n ≥ S, (permutationCount (n+d) : ℤ) ≡
      (permutationCount n : ℤ) [ZMOD a*b]) ↔
      max (leastPreperiod a) (leastPreperiod b) ≤ S ∧
        Nat.lcm (leastPeriod a) (leastPeriod b) ∣ d := by
  have H (n : ℕ) := @Int.modEq_and_modEq_iff_modEq_mul
    (permutationCount (n+d) : ℤ) (permutationCount n : ℤ) (a : ℤ) (b : ℤ)
    (by simpa using hab)
  constructor
  · intro h
    have H₁ := (odd_modulus_classification a ha ha' S d hd).1
      (fun i hi => ((H i).2 (by simpa only [Nat.cast_mul] using h i hi)).1)
    have H₂ := (odd_modulus_classification b hb hb' S d hd).1
      (fun i hi => ((H i).2 (by simpa only [Nat.cast_mul] using h i hi)).2)
    exact ⟨max_le H₁.1 H₂.1,Nat.lcm_dvd H₁.2 H₂.2⟩
  · rintro ⟨hs,hdiv⟩ n hn
    have H₁ := (odd_modulus_classification a ha ha' S d hd).2
      ⟨(le_max_left _ _).trans hs, (Nat.dvd_lcm_left _ _).trans hdiv⟩ n hn
    have H₂ := (odd_modulus_classification b hb hb' S d hd).2
      ⟨(le_max_right _ _).trans hs, (Nat.dvd_lcm_right _ _).trans hdiv⟩ n hn
    simpa only [Nat.cast_mul] using (H n).1 ⟨H₁,H₂⟩

#print axioms coprime_odd_product_classification
end APEX.PXP.BalaExactPeriod
