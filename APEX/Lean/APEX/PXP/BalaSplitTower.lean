import APEX.PXP.BalaInertLift
import APEX.PXP.BalaHomogeneousLift

namespace APEX.PXP.BalaExactPeriod
open APEX.PXP.HurwitzGroupAlgebra AddMonoidAlgebra Finset BalaGaussianModes

theorem split_first_difference_lifts (p s k : ℕ) (hp : p.Prime) (hi : p%4=1)
    (hk : p^s ≤ k) (x : AddMonoidAlgebra (Gauss (p^(s+2))) (Gauss (p^(s+2)))) :
    let f := gaussCast (pow_dvd_pow p (show 2 ≤ s+2 by omega))
    let y := pushModes f f.toAddMonoidHom x
    series y (k+(p-1)) ≠ series y k →
      series x (k+(p-1)*p^s) ≠ series x k := by
  let R := Gauss (p^(s+2))
  let S := Gauss (p^2)
  let f : R →+* S := gaussCast (pow_dvd_pow p (show 2 ≤ s+2 by omega))
  let c : S →+* Gauss p := gaussCast (dvd_pow_self p (by decide : 2 ≠ 0))
  have hcomp (b : R) : c (f b) = gaussCast (dvd_pow_self p (by omega : s+2 ≠ 0)) b := by
    exact DFunLike.congr_fun (gaussCast_comp _ _) b
  have hu (b : R) : ∃ u : R, b^((p-1)+1)=b+(p:R)*u := by
    have H := gaussian_mode_reduces_split p (s+1) hp hi b
    obtain ⟨u,hu⟩ := H
    exact ⟨u, by rw [show (p-1)+1=p by have := hp.pos; omega]; linear_combination hu⟩
  have hv (b : S) : ∃ v : S, b^((p-1)+1)=b+(p:S)*v := by
    have H := gaussian_mode_reduces_split p 1 hp hi b
    obtain ⟨v,hv⟩ := H
    exact ⟨v, by rw [show (p-1)+1=p by have := hp.pos; omega]; linear_combination hv⟩
  choose u hu using hu
  choose v hv using hv
  have hz : (p:R)^(s+2)=0 := by
    rw [← Nat.cast_pow]
    ext
    · exact ZMod.natCast_self _
    · rfl
  have hz₂ : (p:S)^2=0 := by
    rw [← Nat.cast_pow]
    ext
    · exact ZMod.natCast_self _
    · rfl
  have h1 (z w : S) (h : (p:S)*z=(p:S)*w) : c z=c w := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (gauss_pow_annihilate_cast p 1 hp.pos (z-w)).1
    rw [pow_one,mul_sub,h,sub_self]
  have h2 (z : S) (h : c z=0) : (p:S)*z=0 := by
    simpa only [pow_one] using (gauss_pow_annihilate_cast p 1 hp.pos z).2 h
  have h3 (z : R) (h : (p:R)^(s+1)*z=0) : c (f z)=0 := by
    rw [hcomp]
    exact (gauss_pow_annihilate_cast p (s+1) hp.pos z).1 h
  have hp2 := hp.two_le
  exact homogeneous_nonzero_lifts hp (by omega) s k (p-1) f c u v hz hz₂ hk
    hu hv h1 h2 h3 x

theorem split_bala_difference_at_index (p s n : ℕ) (hp : p.Prime) (hi : p%4=1)
    (hn : p^s ≤ 4*n+3)
    (hbad : oddResidue (p^2) (n+(p-1)/4) ≠ oddResidue (p^2) n) :
    oddResidue (p^(s+2)) (n+((p-1)/4)*p^s) ≠ oddResidue (p^(s+2)) n := by
  have h₂ : p ≠ 2 := by omega
  have hc := prime_pow_coprime_two p (s+2) hp h₂
  have hc₂ := prime_pow_coprime_two p 2 hp h₂
  let f : Gauss (p^(s+2)) →+* Gauss (p^2) := gaussCast (pow_dvd_pow p (by omega : 2≤s+2))
  obtain ⟨x,hx⟩ := gauss_bala_series p (s+2) hp h₂
  let y := pushModes f f.toAddMonoidHom x
  have hy (j : ℕ) : series y (4*j+3) = (balaCoeff j : Gauss (p^2)) := by
    rw [show series y (4*j+3) = f (series x (4*j+3)) from series_pushModes _ _ _,
      hx, map_intCast]
  have h4 : 4*((p-1)/4)=p-1 := Nat.mul_div_cancel' (show 4 ∣ p-1 by omega)
  have H (k : ℕ) : 4*(n+((p-1)/4)*k)+3 = 4*n+3+(p-1)*k := by
    calc
      _ = 4*n+3+(4*((p-1)/4))*k := by ring
      _ = _ := by rw [h4]
  have bad : series y (4*n+3+(p-1)) ≠ series y (4*n+3) := by
    rw [← show 4*(n+(p-1)/4)+3=4*n+3+(p-1) by simpa only [mul_one] using H 1,
      hy,hy]
    intro h
    apply hbad
    rw [oddResidue_eq _ hc₂,oddResidue_eq _ hc₂]
    exact congrArg QuadraticAlgebra.re h
  have HB := split_first_difference_lifts p s (4*n+3) hp hi hn x bad
  rw [← H, hx, hx] at HB
  intro h
  rw [oddResidue_eq _ hc,oddResidue_eq _ hc] at h
  apply HB
  simpa only [map_intCast] using congrArg (algebraMap (ZMod (p^(s+2))) (Gauss (p^(s+2)))) h

open ExactPeriod in
theorem split_period_lifts_from_square (p s : ℕ) (hp : p.Prime) (hi : p%4=1)
    (hbase : leastPeriod p = (p-1)/4)
    (hbad : ¬ Tail (oddResidue (p^2)) 0 ((p-1)/4)) :
    leastPeriod (p^(s+2)) = ((p-1)/4)*p^(s+1) := by
  have h₂ : p ≠ 2 := by omega
  let d := (p-1)/4
  let N := max ((s+2)/4) (p^s)
  have hP : Tail (oddResidue (p^(s+2))) N (d*p^(s+1)) :=
    tail_mono (odd_prime_power_split_shift p (s+1) hp hi) (le_max_left _ _)
  have hP₂ : Tail (oddResidue (p^2)) 0 (d*p) := by
    simpa [d] using odd_prime_power_split_shift p 1 hp hi
  have hdpos : 0 < d := by
    have H := hp.two_le
    have K : 4 ∣ p-1 := by omega
    dsimp [d]
    omega
  have hb : ¬ Tail (oddResidue (p^(s+2))) N (d*p^s) := by
    intro ht
    apply hbad
    apply tail_transfer (N := N) hP₂ (Nat.mul_pos hdpos hp.pos)
    intro n hn
    by_contra h
    have ht' : p^s ≤ n := (le_max_right _ _).trans hn
    exact split_bala_difference_at_index p s n hp hi (by omega) h (ht n hn)
  have := leastPeriod_lift_of_failed_penultimate p s N hp h₂
    (by simpa only [hbase] using hP) (by simpa only [hbase] using hb)
  simpa only [hbase] using this

open ExactPeriod in
theorem five_leastPeriod (s : ℕ) : leastPeriod (5^(s+1)) = 5^s := by
  have base : leastPeriod 5 = 1 := by
    apply Nat.dvd_antisymm _ (one_dvd _)
    exact leastPeriod_dvd_tail (by decide : 5 ∣ 5) (by decide) (by decide) (by decide)
      (odd_prime_power_split_shift 5 0 (by decide) (by decide))
  cases s with
  | zero => simpa using base
  | succ s =>
    simpa only [show (5-1)/4=1 by decide, one_mul] using split_period_lifts_from_square 5 s (by decide) (by decide) base
      (fun h => (by decide : ¬ 5 ∣ 1) ((split_mod25_exact 0 1).1 h))

open ExactPeriod in
theorem thirteen_leastPeriod (s : ℕ) : leastPeriod (13^(s+1)) = 3*13^s := by
  have hc : Nat.Coprime 2 13 := by decide
  have hBig := oddResidue_tail 13 hc (by decide)
  have hB := ((mem_periods hBig (Nat.factorial_pos (13^2))).mp
    (exactPeriod_mem hBig (Nat.factorial_pos (13^2)))).2.2
  have base : leastPeriod 13 = 3 := by
    apply Nat.dvd_antisymm
    · exact leastPeriod_dvd_tail (by decide : 13 ∣ 13) hc hc (by decide)
        ((split_mod13_exact 0 3).2 (dvd_refl _))
    · exact (split_mod13_exact _ _).1 hB
  have hb : ¬ Tail (oddResidue (13^2)) 0 3 := by
    intro h
    have H := h 0 (by decide)
    change oddResidue 169 3 = oddResidue 169 0 at H
    rw [← oddTable_correct 169 4 3 (by decide) (by decide) (by decide),
      ← oddTable_correct 169 4 0 (by decide) (by decide) (by decide)] at H
    exact (by decide : (((oddTable 169 4)[3]?.getD 0 : ℤ) : ZMod 169) ≠
      (((oddTable 169 4)[0]?.getD 0 : ℤ) : ZMod 169)) H
  cases s with
  | zero => simpa using base
  | succ s =>
    exact split_period_lifts_from_square 13 s (by decide) (by decide) base hb

#print axioms split_period_lifts_from_square
#print axioms five_leastPeriod
#print axioms thirteen_leastPeriod
end APEX.PXP.BalaExactPeriod
