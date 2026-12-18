import APEX.PXP.BalaSharpLift

namespace APEX.PXP.BalaExplicitModes
open Finset AddMonoidAlgebra HurwitzModes HurwitzGroupAlgebra
open BalaGaussianModes BalaExactPeriod ExactPeriod

/-- An explicit finite exponent gives an inverse for any normalized
Hurwitz denominator over a prime-power-torsion coefficient ring. -/
theorem normalized_den_pow {R ι : Type*} [CommRing R] [Fintype ι]
    (p s : ℕ) (hp : p.Prime) (hz : ((p^(s+1) : ℕ) : R) = 0)
    (w b : ι → R) (hw : ∑ i, w i = 1) :
    (∑ i, single (b i) (w i))^(p^(s+1)*p^s) = (1 : AddMonoidAlgebra R R) := by
  let A := AddMonoidAlgebra R R
  let d : A := ∑ i, single (b i) (w i)
  let I : Ideal A := Ideal.span {(p : A)}
  let π := Ideal.Quotient.mk I
  have hφ : π (d^(p^(s+1))) = 1 := by
    rcases subsingleton_or_nontrivial (A ⧸ I) with hs | hn
    · exact Subsingleton.elim _ _
    have hzero : (p : A ⧸ I) = 0 := by
      rw [← map_natCast π, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : CharP (A ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).2 hzero
    have hz' : ∀ i, (p^(s+1)) • b i = 0 := fun i => by rw [nsmul_eq_mul, hz, zero_mul]
    change π ((∑ i, single (b i) (w i))^(p^(s+1))) = 1
    rw [map_pow, map_sum, sum_pow_char_pow p]
    let ψ : R →+* A ⧸ I := π.comp (AddMonoidAlgebra.singleZeroRingHom (R := R) (M := R))
    calc
      _ = ∑ i, (ψ (w i))^(p^(s+1)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← map_pow, show (single (b i) (w i) : A)^(p^(s+1)) =
          single 0 ((w i)^(p^(s+1))) by
            exact (AddMonoidAlgebra.single_pow _ _ _).trans (congrArg (fun z => single z _) (hz' i)),
          ← map_pow]
        rfl
      _ = 1 := by rw [← sum_pow_char_pow p, ← map_sum, hw, map_one, one_pow]
  have hmem : d^(p^(s+1)) - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hφ, map_one, sub_self]
  have H := pow_lift_sub p hp (d^(p^(s+1))) 1 (Ideal.mem_span_singleton.mp hmem) s
  have hzA : (p : A)^(s+1) = 0 := by
    rw [← Nat.cast_pow, AddMonoidAlgebra.natCast_def, hz, single_zero]
  rwa [hzA, zero_dvd_iff, one_pow, ← pow_mul, sub_eq_zero] at H

#print axioms normalized_den_pow

noncomputable def numElement {R : Type*} [CommRing R] (h i : R) : AddMonoidAlgebra R R :=
  ∑ j, single (numB i j) (numW h i j)

noncomputable def denElement {R : Type*} [CommRing R] (h i : R) : AddMonoidAlgebra R R :=
  ∑ j, single (denB i j) (denW h j)

noncomputable def quotientElement {R : Type*} [CommRing R] (p s : ℕ) (h i : R) :
    AddMonoidAlgebra R R :=
  numElement h i * (denElement h i)^(p^(s+1)*p^s-1)

/-- The finite mode weights are given by an explicit group algebra product,
not by selecting an arbitrary exponential representation. -/
theorem quotient_coeff {R : Type*} [CommRing R] [Fintype R]
    (p s : ℕ) (hp : p.Prime) (hz : ((p^(s+1) : ℕ) : R) = 0)
    (h i : R) (hh : 2*h = 1) (hi : i^2 = -1) (n : ℕ) :
    (balaCoeff n : R) = ∑ b : R, (quotientElement p s h i).coeff b * b^(4*n+3) := by
  have hw : ∑ j, denW h j = 1 := by
    simp [Fin.sum_univ_succ, denW]
    linear_combination (2*h^2+h+1) * hh
  let d := denElement h i
  have hd : d^(p^(s+1)*p^s) = 1 := normalized_den_pow p s hp hz _ _ hw
  have hpos : 0 < p^(s+1)*p^s := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hp.pos _)
  let e := quotientElement p s h i
  have hq : e*d = numElement h i := by
    change (numElement h i * d^(p^(s+1)*p^s-1))*d = _
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt hpos), hd, mul_one]
  let q := series e
  have hsd (k : ℕ) : series d k = expand (denW h) (denB i) k := by
    simp [d,denElement,series,expand]
  have hsn (k : ℕ) : series (numElement h i) k = expand (numW h i) (numB i) k := by
    simp [numElement,series,expand]
  have he (k : ℕ) : convolution q (expand (denW h) (denB i)) k =
      expand (numW h i) (numB i) k := by
    rw [← funext hsd, show q = series e from rfl, ← series_mul, hq, hsn]
  have he' (m : ℕ) : q (4*m+3) = (balaCoeff m : R) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have H := gaussian_quotient_rec h i hh hi q he m
      have K := congrArg (Int.castRingHom R) (balaCoeff_rec m)
      change ((2 * balaCoeff m + ∑ k ∈ range m, ((4*m+3).choose (4*k+3) : ℤ) *
        (-4)^(m-k) * balaCoeff k : ℤ) : R) = ((2 : ℤ) : R) at K
      push_cast at K
      rw [sum_congr rfl (fun k hk => by rw [ih k (mem_range.mp hk)])] at H
      calc
        q (4*m+3) = h*(2*q (4*m+3)) := by linear_combination -q (4*m+3)*hh
        _ = h*(2*(balaCoeff m : R)) := by rw [add_right_cancel (H.trans K.symm)]
        _ = (balaCoeff m : R) := by linear_combination (balaCoeff m : R)*hh
  rw [← he', show q = series e from rfl, series_expand]
  rfl

#print axioms quotient_coeff

abbrev G (m : ℕ) := QuadraticAlgebra (ZMod m) (-1) 0

def half (m : ℕ) : G m := (algebraMap (ZMod m) (G m)) ((2 : ZMod m)⁻¹)

noncomputable def spectralDifference (m p s d n : ℕ) [NeZero m] : G m := by
  letI : Fintype (G m) :=
    Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (-1 : ZMod m) 0).symm
  exact ∑ b : G m, (quotientElement p s (half m) QuadraticAlgebra.omega).coeff b *
    b^(4*n+3) * (b^(4*d)-1)

theorem spectralDifference_eq (p s d n : ℕ) (hp : p.Prime) (h₂ : p ≠ 2)
    [NeZero (p^(s+1))] :
    spectralDifference (p^(s+1)) p s d n =
      (algebraMap (ZMod (p^(s+1))) (G (p^(s+1))))
        (oddResidue (p^(s+1)) (n+d) - oddResidue (p^(s+1)) n) := by
  let r := s+1
  let m := p^r
  let f := algebraMap (ZMod m) (G m)
  let : Fintype (G m) :=
    Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (-1 : ZMod m) 0).symm
  have hz : (m : G m) = 0 := by
    ext
    · exact ZMod.natCast_self m
    · rfl
  have hc := prime_pow_coprime_two p r hp h₂
  have hh : (2 : G m)*half m = 1 := by
    change (2 : G m) * f ((2 : ZMod m)⁻¹) = 1
    rw [show (2 : G m) = f 2 by exact (map_ofNat f 2).symm, ← map_mul]
    simpa [f] using congrArg f (ZMod.coe_mul_inv_eq_one 2 hc)
  let i : G m := QuadraticAlgebra.omega
  have hi : i^2 = -1 := by
    rw [pow_two]
    change QuadraticAlgebra.omega * QuadraticAlgebra.omega = (-1 : G m)
    rw [QuadraticAlgebra.omega_mul_omega_eq_mk]
    ext <;> simp [G] <;> rfl
  change spectralDifference m p s d n = f (oddResidue m (n+d) - oddResidue m n)
  rw [map_sub, oddResidue_eq m hc, oddResidue_eq m hc, map_intCast, map_intCast,
    quotient_coeff p s hp hz (half m) i hh hi,
    quotient_coeff p s hp hz (half m) i hh hi, ← Finset.sum_sub_distrib]
  unfold spectralDifference
  apply Finset.sum_congr rfl
  intro b _
  rw [show 4*(n+d)+3 = (4*n+3)+4*d by omega, pow_add]
  ring

def standardShift (p s : ℕ) : ℕ := ((p^2-1)/4)*p^s

theorem standardShift_pos (p s : ℕ) (hp : p.Prime) (h₂ : p ≠ 2) :
    0 < standardShift p s := by
  unfold standardShift
  apply Nat.mul_pos _ (pow_pos hp.pos _)
  have he : 3 ≤ p := by have H := hp.two_le; omega
  have H := Nat.pow_le_pow_left he 2
  omega

noncomputable def momentPreperiod (p s : ℕ) [NeZero (p^(s+1))] : ℕ := by
  classical
  exact ((range ((s+1)/4)).filter (fun n =>
    spectralDifference (p^(s+1)) p s (standardShift p s) n ≠ 0)).sup (·+1)

/-- Exact symbolic transient length, using only floor(r/4) mode tests.
The filter is applied to the summed mode differences, so cancellations count. -/
theorem momentPreperiod_eq_least (p s : ℕ) (hp : p.Prime) (h₂ : p ≠ 2)
    [NeZero (p^(s+1))] : momentPreperiod p s = leastPreperiod (p^(s+1)) := by
  classical
  let m := p^(s+1)
  have he (n : ℕ) : spectralDifference m p s (standardShift p s) n = 0 ↔
      oddResidue m (n+standardShift p s) = oddResidue m n := by
    rw [spectralDifference_eq _ _ _ _ hp h₂]
    constructor
    · intro h
      have hh := congrArg QuadraticAlgebra.re h
      change oddResidue m (n+standardShift p s) - oddResidue m n = 0 at hh
      exact sub_eq_zero.mp hh
    · intro h
      rw [h,sub_self,map_zero]
  have H : momentPreperiod p s =
      exactPreperiod (oddResidue m) ((s+1)/4) (standardShift p s) := by
    unfold momentPreperiod exactPreperiod
    congr 1
    ext n
    simp only [mem_filter]
    exact and_congr_right (fun _ => not_congr (he n))
  rw [H]
  have hshort := odd_prime_power_small_shift p s hp h₂
  have hc := prime_pow_coprime_two p (s+1) hp h₂
  have hlong := oddResidue_tail m hc (pow_pos hp.pos _)
  have hl : 0 < baseShift m := Nat.factorial_pos _
  apply le_antisymm
  · exact (exactPreperiod_le_iff hshort).mpr
      (tail_transfer ((exactPreperiod_le_iff hlong).mp le_rfl) hl hshort)
  · exact (exactPreperiod_le_iff hlong).mpr
      (tail_transfer ((exactPreperiod_le_iff hshort).mp le_rfl) (standardShift_pos p s hp h₂) hlong)

#print axioms spectralDifference_eq
#print axioms momentPreperiod_eq_least

theorem spectralDifference_zero_iff (p s d n : ℕ) (hp : p.Prime) (h₂ : p ≠ 2)
    [NeZero (p^(s+1))] :
    spectralDifference (p^(s+1)) p s d n = 0 ↔
      oddResidue (p^(s+1)) (n+d) = oddResidue (p^(s+1)) n := by
  rw [spectralDifference_eq _ _ _ _ hp h₂]
  constructor
  · intro h
    have hh := congrArg QuadraticAlgebra.re h
    exact sub_eq_zero.mp hh
  · intro h
    rw [h,sub_self,map_zero]

noncomputable def momentPeriods (p s : ℕ) [NeZero (p^(s+1))] : Finset ℕ := by
  classical
  exact (standardShift p s).divisors.filter (fun d => 0 < d ∧
    ∀ j ∈ range ((p^(s+1))^2),
      spectralDifference (p^(s+1)) p s d ((s+1)/4+j) = 0)

/-- Symbolic formula for the least period for any odd prime-power modulus.
This leaves the finite moment sums unevaluated; it is not a prime-only lifting law. -/
theorem leastPeriod_eq_min_moments (p s : ℕ) (hp : p.Prime) (h₂ : p ≠ 2)
    [NeZero (p^(s+1))] :
    ∃ h : (momentPeriods p s).Nonempty,
      leastPeriod (p^(s+1)) = (momentPeriods p s).min' h := by
  classical
  let m := p^(s+1)
  let N := (s+1)/4
  let T := standardShift p s
  have hshort : Tail (oddResidue m) N T := odd_prime_power_small_shift p s hp h₂
  have ht : 0 < T := standardShift_pos p s hp h₂
  let P := exactPeriod (oddResidue m) N T
  have hp0 : 0 < P := ((mem_periods hshort ht).mp (exactPeriod_mem hshort ht)).2.1
  have hP : Tail (oddResidue m) N P := (exactPeriod_dvd_iff hshort ht).mpr (dvd_refl _)
  have he (d : ℕ) : d ∈ momentPeriods p s ↔ d ∣ T ∧ 0 < d ∧ Tail (oddResidue m) N d := by
    unfold momentPeriods
    rw [mem_filter, Nat.mem_divisors, odd_prime_power_window _ _ hp h₂]
    simp only [mem_range, spectralDifference_zero_iff _ _ _ _ hp h₂]
    change (d ∣ T ∧ T ≠ 0) ∧ (0 < d ∧ _) ↔ d ∣ T ∧ 0 < d ∧ _
    simp [ht.ne',N]
  have hmem : P ∈ momentPeriods p s :=
    (he P).mpr ⟨(exactPeriod_dvd_iff hshort ht).mp hshort,hp0,hP⟩
  have hne : (momentPeriods p s).Nonempty := ⟨P,hmem⟩
  refine ⟨hne,?_⟩
  have hmin : (momentPeriods p s).min' hne = P := by
    apply le_antisymm (min'_le _ _ hmem)
    have h := (he _).mp (min'_mem _ hne)
    exact Nat.le_of_dvd h.2.1 ((exactPeriod_dvd_iff hshort ht).mp h.2.2)
  rw [hmin]
  have hlong := oddResidue_tail m (prime_pow_coprime_two p (s+1) hp h₂) (pow_pos hp.pos _)
  have hl : 0 < baseShift m := Nat.factorial_pos _
  let Q := leastPeriod m
  have hQ : Tail (oddResidue m) (baseCutoff m) Q :=
    (exactPeriod_dvd_iff hlong hl).mpr (dvd_refl _)
  exact Nat.dvd_antisymm
    ((exactPeriod_dvd_iff hlong hl).mp (tail_transfer hlong hl hP))
    ((exactPeriod_dvd_iff hshort ht).mp (tail_transfer hshort ht hQ))

#print axioms leastPeriod_eq_min_moments
end APEX.PXP.BalaExplicitModes
