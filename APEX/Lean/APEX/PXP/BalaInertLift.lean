import APEX.PXP.BalaGaussKernel
import APEX.PXP.BalaDerivativeTransfer

namespace APEX.PXP.BalaExactPeriod
open APEX.PXP.HurwitzGroupAlgebra AddMonoidAlgebra Finset

theorem inert_first_difference_lifts (p s k : ℕ) (hp : p.Prime) (hi : p%4=3)
    (hk : s+2 ≤ k) (x : AddMonoidAlgebra (Gauss (p^(s+2))) (Gauss (p^(s+2)))) :
    let f := gaussCast (pow_dvd_pow p (show 2 ≤ s+2 by omega))
    let y := pushModes f f.toAddMonoidHom x
    series y (k+(p^2-1)) ≠ series y k →
      series x (k+(p^2-1)*p^s) ≠ series x k := by
  let R := Gauss (p^(s+2))
  let S := Gauss (p^2)
  let f : R →+* S := gaussCast (pow_dvd_pow p (show 2 ≤ s+2 by omega))
  let c : S →+* Gauss p := gaussCast (dvd_pow_self p (by decide : 2 ≠ 0))
  have hcomp (b : R) : c (f b) = gaussCast (dvd_pow_self p (by omega : s+2 ≠ 0)) b := by
    exact DFunLike.congr_fun (gaussCast_comp _ _) b
  have hd (b : R) : (p : S) ∣ f b ↔ (p : R) ∣ b := by
    rw [gauss_p_divides_iff (dvd_pow_self p (by decide : 2 ≠ 0)),
      gauss_p_divides_iff (dvd_pow_self p (by omega : s+2 ≠ 0)), hcomp]
  have hu (b : R) : ∃ u : R, ¬ (p : R) ∣ b → b^(p^2-1)=1+(p:R)*u := by
    by_cases h : (p:R) ∣ b
    · exact ⟨0,fun h' => (h' h).elim⟩
    · obtain ⟨u,hu⟩ := gauss_inert_nondivisible_power hp hi (dvd_pow_self p (by omega : s+2 ≠ 0)) b h
      exact ⟨u,fun _ => hu⟩
  have hv (b : S) : ∃ v : S, ¬ (p : S) ∣ b → b^(p^2-1)=1+(p:S)*v := by
    by_cases h : (p:S) ∣ b
    · exact ⟨0,fun h' => (h' h).elim⟩
    · obtain ⟨v,hv⟩ := gauss_inert_nondivisible_power hp hi (dvd_pow_self p (by decide : 2 ≠ 0)) b h
      exact ⟨v,fun _ => hv⟩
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
  exact first_difference_nonzero_of_squared hp (by omega) s k (p^2-1) f c u v hz hz₂ hk
    hd hu hv h1 h2 h3 x

open BalaGaussianModes FiniteModeWindow ExactPeriod in
theorem gauss_bala_series (p r : ℕ) (hp : p.Prime) (h₂ : p ≠ 2) :
    ∃ x : AddMonoidAlgebra (Gauss (p^r)) (Gauss (p^r)), ∀ n : ℕ,
      series x (4*n+3) = (balaCoeff n : Gauss (p^r)) := by
  let m := p^r
  let _ : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  let A := Gauss m
  let _ : Fintype A := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (-1 : ZMod m) 0).symm
  have hz : (m : A) = 0 := by
    ext
    · exact ZMod.natCast_self m
    · rfl
  let f : ZMod m →+* A := algebraMap _ _
  let h : A := f ((2 : ZMod m)⁻¹)
  have hc₂ := prime_pow_coprime_two p r hp h₂
  have hh : 2*h = 1 := by
    change (2 : A) * f ((2 : ZMod m)⁻¹) = 1
    rw [show (2 : A) = f 2 by exact (map_ofNat f 2).symm, ← map_mul]
    simpa [f] using congrArg f (ZMod.coe_mul_inv_eq_one 2 hc₂)
  let i : A := QuadraticAlgebra.omega
  have hi : i^2 = -1 := by
    rw [pow_two]
    change QuadraticAlgebra.omega * QuadraticAlgebra.omega = (-1 : A)
    rw [QuadraticAlgebra.omega_mul_omega_eq_mk]
    ext <;> simp [A] <;> rfl
  obtain ⟨w, hw⟩ := gaussian_modes_weighted p r hp hz h i hh hi
  refine ⟨∑ b : A, single b (w b), fun n => ?_⟩
  rw [hw]
  change evaluate (4*n+3) (∑ b : A, single b (w b)) = _
  rw [map_sum]
  simp only [evaluate_single, modes, pow_add, pow_mul]
  apply Finset.sum_congr rfl
  intro b _
  ring

open BalaGaussianModes in
theorem inert_bala_difference_at_index (p s n : ℕ) (hp : p.Prime) (hi : p%4=3)
    (hn : s+2 ≤ 4*n+3)
    (hbad : oddResidue (p^2) (n+(p^2-1)/4) ≠ oddResidue (p^2) n) :
    oddResidue (p^(s+2)) (n+((p^2-1)/4)*p^s) ≠ oddResidue (p^(s+2)) n := by
  have h₂ : p ≠ 2 := by omega
  have hc := prime_pow_coprime_two p (s+2) hp h₂
  have hc₂ := prime_pow_coprime_two p 2 hp h₂
  let f : Gauss (p^(s+2)) →+* Gauss (p^2) := gaussCast (pow_dvd_pow p (by omega : 2≤s+2))
  obtain ⟨x,hx⟩ := gauss_bala_series p (s+2) hp h₂
  let y := pushModes f f.toAddMonoidHom x
  have hy (j : ℕ) : series y (4*j+3) = (balaCoeff j : Gauss (p^2)) := by
    rw [show series y (4*j+3) = f (series x (4*j+3)) from series_pushModes _ _ _,
      hx, map_intCast]
  have h4 : 4*((p^2-1)/4)=p^2-1 := Nat.mul_div_cancel' (four_dvd_square_sub_one p hp h₂)
  have H (k : ℕ) : 4*(n+((p^2-1)/4)*k)+3 = 4*n+3+(p^2-1)*k := by
    calc
      _ = 4*n+3+(4*((p^2-1)/4))*k := by ring
      _ = _ := by rw [h4]
  have bad : series y (4*n+3+(p^2-1)) ≠ series y (4*n+3) := by
    rw [← show 4*(n+(p^2-1)/4)+3=4*n+3+(p^2-1) by simpa only [mul_one] using H 1,
      hy,hy]
    intro h
    apply hbad
    rw [oddResidue_eq _ hc₂,oddResidue_eq _ hc₂]
    exact congrArg QuadraticAlgebra.re h
  have HB := inert_first_difference_lifts p s (4*n+3) hp hi hn x bad
  rw [← H, hx, hx] at HB
  intro h
  rw [oddResidue_eq _ hc,oddResidue_eq _ hc] at h
  apply HB
  simpa only [map_intCast] using congrArg (algebraMap (ZMod (p^(s+2))) (Gauss (p^(s+2)))) h

open ExactPeriod in
theorem inert_period_lifts_from_square (p s : ℕ) (hp : p.Prime) (hi : p%4=3)
    (hbase : leastPeriod p = (p^2-1)/4)
    (hbad : ¬ Tail (oddResidue (p^2)) 0 ((p^2-1)/4)) :
    leastPeriod (p^(s+2)) = ((p^2-1)/4)*p^(s+1) := by
  have h₂ : p ≠ 2 := by omega
  let d := (p^2-1)/4
  let N := (s+2)/4
  have hP : Tail (oddResidue (p^(s+2))) N (d*p^(s+1)) :=
    odd_prime_power_small_shift p (s+1) hp h₂
  have hP₂ : Tail (oddResidue (p^2)) 0 (d*p) := by
    simpa [d] using odd_prime_power_small_shift p 1 hp h₂
  have hdpos : 0 < d := by
    have H := Nat.pow_le_pow_left hp.two_le 2
    have K := four_dvd_square_sub_one p hp h₂
    dsimp [d]
    omega
  have hb : ¬ Tail (oddResidue (p^(s+2))) N (d*p^s) := by
    intro ht
    apply hbad
    apply tail_transfer hP₂ (Nat.mul_pos hdpos hp.pos)
    intro n hn
    by_contra h
    exact inert_bala_difference_at_index p s n hp hi (by dsimp [N] at hn; omega) h (ht n hn)
  have := leastPeriod_lift_of_failed_penultimate p s N (hp) h₂
    (by simpa only [hbase] using hP) (by simpa only [hbase] using hb)
  simpa only [hbase] using this

open ExactPeriod in
theorem seven_leastPeriod (s : ℕ) : leastPeriod (7^(s+1)) = 12*7^s := by
  have hc : Nat.Coprime 2 7 := by decide
  have hBig := oddResidue_tail 7 hc (by decide)
  have hB := ((mem_periods hBig (Nat.factorial_pos (7^2))).mp
    (exactPeriod_mem hBig (Nat.factorial_pos (7^2)))).2.2
  have base : leastPeriod 7 = 12 := by
    apply Nat.dvd_antisymm
    · exact leastPeriod_dvd_tail (by decide : 7 ∣ 7) hc hc (by decide)
        ((odd_seven_exact 0 12).2 (dvd_refl _))
    · exact (odd_seven_exact _ _).1 hB
  cases s with
  | zero => simpa using base
  | succ s =>
    exact inert_period_lifts_from_square 7 s (by decide) (by decide) base mod49_seeds.1

open ExactPeriod in
theorem three_leastPeriod (s : ℕ) : leastPeriod (3^(s+1)) = 2*3^s := by
  have hc : Nat.Coprime 2 3 := by decide
  have h₃ : Tail (oddResidue 3) 0 2 := odd_prime_power_small_shift 3 0 (by decide) (by decide)
  have hn : ¬ Tail (oddResidue 3) 0 1 := by
    intro h
    have H := h 0 (by decide)
    have E (j : ℕ) (hj : j < 2) := oddTable_correct 3 2 j (by decide) (by decide) hj
    have H₀ : (oddTable 3 2)[0]? = some 1 := by decide
    have H₁ : (oddTable 3 2)[1]? = some 2 := by decide
    change oddResidue 3 1 = oddResidue 3 0 at H
    rw [← E 1 (by decide), ← E 0 (by decide), H₀,H₁] at H
    exact (by decide : (2 : ZMod 3) ≠ 1) H
  have hBig := oddResidue_tail 3 hc (by decide)
  have hB := ((mem_periods hBig (Nat.factorial_pos (3^2))).mp
    (exactPeriod_mem hBig (Nat.factorial_pos (3^2)))).2.2
  have base : leastPeriod 3 = 2 := by
    have hs := leastPeriod_dvd_tail (by decide : 3 ∣ 3) hc hc (by decide) h₃
    have H : leastPeriod 3 = 1 ∨ leastPeriod 3 = 2 := by
      have hh := Nat.le_of_dvd (by decide : 0 < 2) hs
      rcases hd : leastPeriod 3 with _ | k
      · simp [hd] at hs
      · omega
    rcases H with h|h
    · change Tail (oddResidue 3) (baseCutoff 3) (leastPeriod 3) at hB
      rw [h] at hB
      exact (hn (tail_transfer h₃ (by decide) hB)).elim
    · exact h
  cases s with
  | zero => simpa using base
  | succ s =>
    apply inert_period_lifts_from_square 3 s (by decide) (by decide) base
    intro h
    exact (by decide : ¬ 6 ∣ 2) ((odd_nine_exact 0 2).1 h)

#print axioms inert_first_difference_lifts
#print axioms gauss_bala_series
#print axioms inert_bala_difference_at_index
#print axioms inert_period_lifts_from_square
#print axioms seven_leastPeriod
#print axioms three_leastPeriod
end APEX.PXP.BalaExactPeriod
