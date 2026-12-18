import APEX.PXP.BalaOddLiftSeeds

namespace APEX.PXP.BalaExactPeriod

theorem odd_prime_first_lift_zero {R : Type*} [CommSemiring R] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (x : R) (s : ℕ) (hz : (p : R)^(s+2)=0) :
    (1 + (p : R) * x) ^ (p ^ s) = 1 + (p : R) ^ (s+1) * x := by
  obtain ⟨z,h⟩ := odd_prime_first_lift hp hp3 x s
  simpa [hz] using h

open Classical in
theorem mode_first_difference {R : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (b u : R) (s k L : ℕ)
    (hz : (p : R)^(s+2)=0) (hk : s+2 ≤ k)
    (hb : b^L = 1 + (p : R)*u ∨ (p : R) ∣ b) :
    b^(k+L*p^s) - b^k =
    if (p : R) ∣ b then 0 else (p : R)^(s+1)*(b^k*u) := by
  classical
  by_cases hn : (p : R) ∣ b
  · obtain ⟨v,rfl⟩ := hn
    have H : ((p : R)*v)^k = 0 := by
      obtain ⟨z,h⟩ := pow_dvd_pow (p : R) hk
      rw [mul_pow,h,hz,zero_mul,zero_mul]
    rw [pow_add,H,zero_mul,sub_zero,ite_eq_left (dvd_mul_right _ _)]
  · have H := hb.resolve_right hn
    rw [ite_eq_right hn,pow_add,pow_mul,H,odd_prime_first_lift_zero hp hp3 u s hz]
    ring

open Classical in
/-- Exact first difference of a finite exponential expansion in one
local factor. This is a linear identity, not a prime-period assertion. -/
theorem sum_mode_first_difference {R A : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (S : Finset A) (c b u : A → R) (s k L : ℕ)
    (hz : (p : R)^(s+2)=0) (hk : s+2 ≤ k)
    (hb : ∀ a ∈ S, b a ^ L = 1 + (p : R) * u a ∨ (p : R) ∣ b a) :
    (∑ a ∈ S, c a * b a ^ (k + L * p ^ s)) - (∑ a ∈ S, c a * b a ^ k) =
    (p : R) ^ (s + 1) * (∑ a ∈ S, if (p : R) ∣ b a then 0 else c a * (b a ^ k * u a)) := by
  classical
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← mul_sub, mode_first_difference hp hp3 (b a) (u a) s k L hz hk (hb a ha)]
  split_ifs <;> ring

/-- Once a base period divides every tail period and its maximal prime-power
lift is a period, failure of the penultimate lift certifies minimality.
No assumption that the base is coprime to p is needed for this implication. -/
theorem exact_period_of_failed_penultimate {A : Type*} [DecidableEq A]
    (x : ℕ → A) (N d p s : ℕ) (hd : 0 < d) (hp : p.Prime)
    (ht : ExactPeriod.Tail x N (d * p^(s+1)))
    (hbase : ∀ t, ExactPeriod.Tail x N t → d ∣ t)
    (hbad : ¬ ExactPeriod.Tail x N (d * p^s)) :
    ExactPeriod.exactPeriod x N (d * p^(s+1)) = d * p^(s+1) := by
  let T := d * p^(s+1)
  have hT : 0 < T := Nat.mul_pos hd (pow_pos hp.pos _)
  let m := ExactPeriod.exactPeriod x N T
  have H (t : ℕ) : ExactPeriod.Tail x N t ↔ m ∣ t :=
    ExactPeriod.exactPeriod_dvd_iff ht hT
  obtain ⟨q,hq⟩ := hbase m ((H m).mpr (dvd_refl _))
  have hq' : q ∣ p^(s+1) := by
    apply Nat.dvd_of_mul_dvd_mul_left hd
    rw [← hq]
    exact (H T).mp ht
  obtain ⟨j,hj,hj'⟩ := (Nat.dvd_prime_pow hp).mp hq'
  have hj'': ¬ j ≤ s := by
    intro hjs
    apply hbad
    apply (H _).mpr
    rw [hq, hj']
    exact Nat.mul_dvd_mul_left d (pow_dvd_pow _ hjs)
  change m = T
  rw [hq, hj', show j = s+1 by omega]

theorem tail_reduces_of_modulus_dvd {m n N d : ℕ} (hmn : m ∣ n)
    (hm : Nat.Coprime 2 m) (hn : Nat.Coprime 2 n)
    (ht : ExactPeriod.Tail (oddResidue n) N d) :
    ExactPeriod.Tail (oddResidue m) N d := by
  intro k hk
  have H := congrArg (ZMod.castHom hmn (ZMod m)) (ht k hk)
  simpa only [oddResidue_eq _ hm, oddResidue_eq _ hn, map_intCast] using H

theorem leastPeriod_dvd_tail {m n N d : ℕ} (hmn : m ∣ n)
    (hm : Nat.Coprime 2 m) (hn : Nat.Coprime 2 n) (hmpos : 0 < m)
    (ht : ExactPeriod.Tail (oddResidue n) N d) :
    leastPeriod m ∣ d := by
  have hBase := oddResidue_tail m hm hmpos
  have hPos := Nat.factorial_pos (m^2)
  exact (ExactPeriod.exactPeriod_dvd_iff hBase hPos).mp
    (ExactPeriod.tail_transfer hBase hPos (tail_reduces_of_modulus_dvd hmn hm hn ht))

theorem leastPeriod_lift_of_failed_penultimate (p s N : ℕ)
    (hp : p.Prime) (hp₂ : p ≠ 2)
    (ht : ExactPeriod.Tail (oddResidue (p^(s+2))) N (leastPeriod p * p^(s+1)))
    (hbad : ¬ ExactPeriod.Tail (oddResidue (p^(s+2))) N (leastPeriod p * p^s)) :
    leastPeriod (p^(s+2)) = leastPeriod p * p^(s+1) := by
  have hc : Nat.Coprime 2 p := by simpa using prime_pow_coprime_two p 1 hp hp₂
  have hc' := prime_pow_coprime_two p (s+2) hp hp₂
  have hBase := oddResidue_tail p hc hp.pos
  have hBasePos := Nat.factorial_pos (p^2)
  have hd : 0 < leastPeriod p :=
    ((ExactPeriod.mem_periods hBase hBasePos).mp
      (ExactPeriod.exactPeriod_mem hBase hBasePos)).2.1
  have hdiv : p ∣ p^(s+2) := by
    simpa only [pow_one] using (pow_dvd_pow p (show 1 ≤ s+2 by omega))
  have h := exact_period_of_failed_penultimate _ N (leastPeriod p) p s hd hp ht
    (fun t H => leastPeriod_dvd_tail hdiv hc hc' hp.pos H) hbad
  have htpos : 0 < leastPeriod p * p^(s+1) := Nat.mul_pos hd (pow_pos hp.pos _)
  let m := p^(s+2)
  have hM := oddResidue_tail m hc' (pow_pos hp.pos _)
  have hMpos := Nat.factorial_pos (m^2)
  have hLocal := (ExactPeriod.mem_periods hM hMpos).mp (ExactPeriod.exactPeriod_mem hM hMpos)
  apply Nat.dvd_antisymm
  · exact leastPeriod_dvd_tail (dvd_refl m) hc' hc' (pow_pos hp.pos _) ht
  · rw [← h]
    exact (ExactPeriod.exactPeriod_dvd_iff ht htpos).mp
      (ExactPeriod.tail_transfer ht htpos hLocal.2.2)

#print axioms tail_reduces_of_modulus_dvd
#print axioms leastPeriod_lift_of_failed_penultimate
#print axioms exact_period_of_failed_penultimate
#print axioms sum_mode_first_difference
#print axioms odd_prime_first_lift_zero
#print axioms mode_first_difference
end APEX.PXP.BalaExactPeriod
