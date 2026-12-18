import APEX.PXP.BalaExactPeriod
import APEX.PXP.FiniteModeWindow
import Mathlib.NumberTheory.Divisors

namespace APEX.PXP.BalaExactPeriod
open Finset ExactPeriod BalaGaussianModes HurwitzGroupAlgebra HurwitzModes FiniteModeWindow

theorem gaussian_modes {R : Type*} [CommRing R] [Fintype R]
    (p r : ℕ) (hp : p.Prime) (hz : ((p^r : ℕ) : R) = 0)
    (h i : R) (hh : 2*h = 1) (hi : i^2 = -1) :
    ∃ w : R → R, ∀ n : ℕ, (balaCoeff n : R) =
      modes univ w (fun b => b^4) n := by
  have hw : ∑ j, denW h j = 1 := by
    simp [Fin.sum_univ_succ, denW]
    linear_combination (2*h^2+h+1) * hh
  obtain ⟨q, ⟨hq, w, hwq⟩, _⟩ := prime_power_quotient_exists p r hp hz
    (denW h) (denB i) (numW h i) (numB i) hw
  have he (m : ℕ) : q (4*m+3) = (balaCoeff m : R) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have H := gaussian_quotient_rec h i hh hi q hq m
      have K := congrArg (Int.castRingHom R) (balaCoeff_rec m)
      change ((2 * balaCoeff m + ∑ k ∈ range m, ((4*m+3).choose (4*k+3) : ℤ) *
        (-4)^(m-k) * balaCoeff k : ℤ) : R) = ((2 : ℤ) : R) at K
      push_cast at K
      rw [sum_congr rfl (fun k hk => by rw [ih k (mem_range.mp hk)])] at H
      calc
        q (4*m+3) = h*(2*q (4*m+3)) := by linear_combination -q (4*m+3)*hh
        _ = h*(2*(balaCoeff m : R)) := by rw [add_right_cancel (H.trans K.symm)]
        _ = (balaCoeff m : R) := by linear_combination (balaCoeff m : R)*hh
  refine ⟨fun b => w b*b^3, fun n => ?_⟩
  rw [← he, hwq]
  unfold expand modes
  apply sum_congr rfl
  intro b _
  simp only [id_eq, pow_add, pow_mul]
  ring

/-- At most m² samples suffice to certify any proposed starting index and
any proposed positive shift for the actual odd-prime-power sequence. -/
theorem odd_prime_power_window (p r : ℕ) (hp : p.Prime) (h₂ : p ≠ 2) (S d : ℕ) :
    Tail (oddResidue (p^r)) S d ↔
      ∀ j < (p^r)^2, oddResidue (p^r) (S+j+d) = oddResidue (p^r) (S+j) := by
  let m := p^r
  let _ : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  let A := QuadraticAlgebra (ZMod m) (-1) 0
  let _ : Fintype A := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (-1 : ZMod m) 0).symm
  have hc : Fintype.card A = m^2 := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd (-1 : ZMod m) 0),
      Fintype.card_prod, ZMod.card, pow_two]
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
  obtain ⟨w, hw⟩ := gaussian_modes p r hp hz h i hh hi
  have H (j k : ℕ) : oddResidue m j = oddResidue m k ↔
      modes univ w (fun (b : A) => b^4) j = modes univ w (fun (b : A) => b^4) k := by
    rw [oddResidue_eq m hc₂, oddResidue_eq m hc₂, ← hw, ← hw]
    constructor
    · intro he
      simpa only [map_intCast] using congrArg f he
    · intro he
      exact congrArg QuadraticAlgebra.re he
  change Tail (oddResidue m) S d ↔ ∀ j < m^2, oddResidue m (S+j+d) = oddResidue m (S+j)
  simpa only [Tail, H, card_univ, hc] using
    (mode_shift_iff (univ : Finset A) w (fun b => b^4) S d)

#print axioms odd_prime_power_window

def shortPeriods (m N T : ℕ) : Finset ℕ :=
  (T.divisors).filter (fun d => 0 < d ∧ ∀ j ∈ range (m^2),
    oddResidue m (N+j+d) = oddResidue m (N+j))

/-- Once any period is known, only its divisors need checking and each
check uses m² equalities, independent of the size of that known period. -/
theorem shortPeriods_exact (p r : ℕ) (hp : p.Prime) (h₂ : p ≠ 2) (N T : ℕ)
    (hT : Tail (oddResidue (p^r)) N T) (ht : 0 < T) :
    let k := exactPeriod (oddResidue (p^r)) N T
    k ∈ shortPeriods (p^r) N T ∧ ∀ d ∈ shortPeriods (p^r) N T, k ≤ d := by
  dsimp only
  let k := exactPeriod (oddResidue (p^r)) N T
  have K := (mem_periods hT ht).1 (exactPeriod_mem hT ht)
  have hk : k ∣ T := (exactPeriod_dvd_iff hT ht).1 hT
  constructor
  · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hk,ht.ne'⟩, K.2.1, fun j hj =>
      (odd_prime_power_window p r hp h₂ N k).1 K.2.2 _ (mem_range.mp hj)⟩
  · intro d hd
    have H := (mem_filter.mp hd).2
    have Hd := (odd_prime_power_window p r hp h₂ N d).2 (fun j hj => H.2 j (mem_range.mpr hj))
    exact Nat.le_of_dvd H.1 ((exactPeriod_dvd_iff hT ht).1 Hd)

theorem exactPreperiod_from_verified_shift (m N T d : ℕ)
    (hT : Tail (oddResidue m) N T) (hd : Tail (oddResidue m) N d)
    (ht : 0 < T) (hd' : 0 < d) :
    exactPreperiod (oddResidue m) N d = exactPreperiod (oddResidue m) N T := by
  apply le_antisymm
  · apply (exactPreperiod_le_iff hd).2
    apply tail_transfer _ ht hd
    exact (exactPreperiod_le_iff hT).1 le_rfl
  · apply (exactPreperiod_le_iff hT).2
    apply tail_transfer _ hd' hT
    exact (exactPreperiod_le_iff hd).1 le_rfl

#print axioms shortPeriods_exact
#print axioms exactPreperiod_from_verified_shift
end APEX.PXP.BalaExactPeriod
