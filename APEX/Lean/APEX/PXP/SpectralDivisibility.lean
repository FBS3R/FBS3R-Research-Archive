import APEX.PXP.TwoUpTwoDownSpectralPeriod
import Mathlib.RingTheory.Coprime.Lemmas

namespace APEX.PXP.TwoUpTwoDown

/-- An odd factor does not change any power-of-two divisibility test. -/
theorem power_two_dvd_mul_odd (r : ℕ) {z : ℤ} (hz : z % 2 = 1) (u : ℤ) :
    (2 : ℤ)^r ∣ u*z ↔ (2 : ℤ)^r ∣ u := by
  have hc : IsCoprime (2 : ℤ) z := by
    refine ⟨-(z/2), 1, ?_⟩
    rw [one_mul, neg_mul]
    omega
  exact (hc.pow_left (m := r)).dvd_mul_right_iff

/-- Exact divisibility profile of the unnormalised even PXP coefficient.
This equivalently says v₂(Cₙ)=2+v₂(n+1). -/
theorem spectral_power_two_iff (n r : ℕ) :
    (2 : ℤ)^r ∣ spectralC n ↔ (2 : ℤ)^r ∣ 4*((n : ℤ)+1) := by
  obtain ⟨z,hz,hm⟩ := pxp_even_mod_1000 n
  change spectralC n = 4*((n : ℤ)+1)*z at hz
  change z ≡ P n [ZMOD 1000] at hm
  obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp hm
  have hP : P n = 1+2*(35*(n:ℤ)+100*(n:ℤ)*((n:ℤ)-1)) := by
    unfold P
    ring
  rw [hP] at hw
  have hOdd : z % 2 = 1 := by omega
  rw [hz, power_two_dvd_mul_odd r hOdd]

/-- The normalized residue profile Q bijects the 250 residue classes. -/
def spectralPermutationValue (x : Fin 250) : Fin 250 :=
  ⟨(spectralQ x.val % 250).toNat, by
    have H := Int.emod_lt_of_pos (spectralQ x.val) (by decide : (0 : ℤ) < 250)
    omega⟩

theorem spectralPermutationValue_bijective : Function.Bijective spectralPermutationValue := by
  have I : Function.Injective spectralPermutationValue := by
    intro x y he
    have h₀ : (spectralQ x.val % 250).toNat = (spectralQ y.val % 250).toNat :=
      congrArg Fin.val he
    have hposx := Int.emod_nonneg (spectralQ x.val) (by decide : (250 : ℤ) ≠ 0)
    have hposy := Int.emod_nonneg (spectralQ y.val) (by decide : (250 : ℤ) ≠ 0)
    have hq : spectralQ x.val ≡ spectralQ y.val [ZMOD 250] := by
      change spectralQ x.val % 250 = spectralQ y.val % 250
      omega
    apply Fin.ext
    rcases le_total x.val y.val with h | h
    · have h' : (y.val-x.val) % 250 = 0 := (spectralQ_shift_iff _ _).1
        (by rw [show x.val + (y.val-x.val) = y.val by omega]; exact hq.symm)
      have hx := x.isLt
      have hy := y.isLt
      omega
    · have h' : (x.val-y.val) % 250 = 0 := (spectralQ_shift_iff _ _).1
        (by rw [show y.val + (x.val-y.val) = x.val by omega]; exact hq)
      have hx := x.isLt
      have hy := y.isLt
      omega
  exact ⟨I, Finite.injective_iff_surjective.mp I⟩

#print axioms spectral_power_two_iff
#print axioms spectralPermutationValue_bijective
end APEX.PXP.TwoUpTwoDown
