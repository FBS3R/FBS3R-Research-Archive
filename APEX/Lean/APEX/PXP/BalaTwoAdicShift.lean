import APEX.PXP.BalaTwoAdicBinomial
import APEX.PXP.BalaTwoAdicRec

namespace APEX.PXP.BalaTwoAdicShift
open Finset APEX.PXP.BalaGaussianModes APEX.PXP.BalaTwoAdicRec APEX.PXP.BalaTwoAdicBinomial
open scoped BigOperators

local notation "R[" s "]" => ZMod (4*2^s)

private def B (s n j : ℕ) : R[s] :=
  2 * (-4)^j * ((4*n+3).choose (4*(j+1)) : R[s])

private theorem B_period (s n j : ℕ) :
    B s (n+2^s) j = B s n j + if j=0 then (↑(2*2^s : ℕ) : R[s]) else 0 := by
  by_cases hj : j=0
  · subst j
    simp only [B, pow_zero, mul_one, ite_true, Nat.zero_add]
    rw [show 4*(n+2^s)+3 = 4*2^s+(4*n+3) by ring]
    exact weighted_vandermonde_first s _
  · rw [ite_eq_right hj, add_zero]
    have w : (2:R[s])*(-4)^j = (-1)^j * 2^(2*(j+1)-1) := by
      rw [show (-(4:R[s])) = (-1)*2^2 by ring, mul_pow, ← pow_mul,
        show 2*(j+1)-1=2*j+1 by omega, pow_succ]
      ring
    simp only [B, w]
    rw [mul_assoc, mul_assoc, show 4*(n+2^s)+3 = 4*2^s+(4*n+3) by ring,
      weighted_vandermonde_higher s _ _ (by omega)]

private theorem B_zero (s n j : ℕ) (h : n ≤ j) :
    B s n j = 0 := by
  simp [B, Nat.choose_eq_zero_of_lt (show 4*n+3<4*(j+1) by omega)]

private theorem twice_half_zero (s : ℕ) : (2:R[s]) * ↑(2*2^s : ℕ) = 0 := by
  have H := ZMod.natCast_self (4*2^s)
  push_cast at H ⊢
  linear_combination H

private theorem half_mul_coeff (s n : ℕ) :
    (↑(2*2^s : ℕ) : R[s]) * (balaCoeff n : R[s]) = (2*2^s : ℕ) := by
  obtain ⟨z, hz⟩ := coeff_odd n
  rw [hz]
  push_cast
  have H := twice_half_zero s
  push_cast at H
  linear_combination ↑z * H

private theorem cast_reflected (s n L : ℕ) (h : n ≤ L) :
    (balaCoeff n : R[s]) = 1 + ∑ j ∈ range L, B s n j * (balaCoeff (n-(j+1)) : R[s]) := by
  calc
    _ = 1 + ∑ j ∈ range n, B s n j * (balaCoeff (n-(j+1)) : R[s]) := by
      conv_lhs => rw [reflected_rec n]
      push_cast
      rfl
    _ = _ := by
      congr 1
      apply sum_subset (range_mono h)
      intro j _ hj
      rw [B_zero s n j (by simpa only [mem_range, not_lt] using hj), zero_mul]

/-- Every dyadic shift differs by exactly the half-modulus, at every index. -/
theorem bala_power_two_half (s n : ℕ) :
    (balaCoeff (n+2^s) : R[s]) = (balaCoeff n : R[s]) + (2*2^s : ℕ) := by
  let T := 2^s
  have ht : 0 < T := by dsimp [T]; positivity
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [cast_reflected s (n+T) (n+T) le_rfl, cast_reflected s n (n+T) (by omega)]
    have H : ∀ j ∈ range (n+T), B s (n+T) j * (balaCoeff (n+T-(j+1)) : R[s]) =
        B s n j * (balaCoeff (n-(j+1)) : R[s]) +
        if j=0 then (↑(2*2^s : ℕ) : R[s]) else 0 := by
      intro j hj
      rw [B_period s n j, add_mul]
      congr 1
      · by_cases hn : n ≤ j
        · rw [B_zero s n j hn, zero_mul, zero_mul]
        · have e : n+T-(j+1) = n-(j+1)+T := by omega
          rw [e, ih _ (by omega), mul_add]
          have hz := twice_half_zero s
          unfold B
          linear_combination ((-4:R[s])^j * ↑((4*n+3).choose (4*(j+1)))) * hz
      · by_cases hz : j=0
        · rw [ite_eq_left hz, half_mul_coeff]
        · simp [hz]
    rw [sum_congr rfl H, sum_add_distrib, add_assoc,
      sum_ite_eq' (range (n+T)) 0, ite_eq_left (mem_range.mpr (by omega))]

private theorem odd_multiple_half (s n k : ℕ) (hk : Odd k) :
    (balaCoeff (n+2^s*k) : R[s]) = (balaCoeff n : R[s]) + (2*2^s : ℕ) := by
  have H (l : ℕ) : (balaCoeff (n+2^s*l) : R[s]) =
      (balaCoeff n : R[s]) + (l:R[s]) * (2*2^s : ℕ) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, bala_power_two_half, ih]
      push_cast
      ring
  rw [H]
  obtain ⟨j, rfl⟩ := hk
  have h := twice_half_zero s
  push_cast at h ⊢
  linear_combination ↑j * h

/-- A pointwise criterion, stronger than minimality of the pure period. -/
theorem bala_power_two_shift_iff (r n d : ℕ) :
    balaCoeff (n+d) ≡ balaCoeff n [ZMOD (2:ℕ)^r] ↔ 2^(r-1) ∣ d := by
  by_cases hd : d=0
  · simp [hd, Int.ModEq.refl]
  let s := multiplicity (2:ℕ) d
  let k := Nat.divMaxPow d 2
  have e : 2^s*k=d := Nat.pow_multiplicity_mul_divMaxPow _ _
  have oddk : Odd k := by
    rw [Nat.odd_iff]
    have hn := Nat.not_dvd_divMaxPow (p := 2) (by decide) hd
    rw [Nat.dvd_iff_mod_eq_zero] at hn
    dsimp [k]; omega
  have H := odd_multiple_half s n k oddk
  rw [e] at H
  have H' : (balaCoeff (n+d) - balaCoeff n : ℤ) ≡ (2*2^s : ℕ) [ZMOD (4*2^s : ℕ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    push_cast
    rw [H]
    push_cast
    ring
  have w₁ : 2^(s+1) = 2*2^s := by rw [pow_succ, mul_comm]
  have w₂ : 2^(s+2) = 4*2^s := by rw [pow_add]; norm_num; ring
  rw [← w₁, ← w₂] at H'
  rw [Nat.pow_dvd_iff_le_multiplicity (by decide : (2:ℕ) ≠ 1) hd]
  have D : ∀ a b : ℕ, a ≤ b → ((2^a : ℕ) : ℤ) ∣ ((2^b : ℕ) : ℤ) := by
    intro a b hab
    exact_mod_cast Nat.pow_dvd_pow 2 hab
  constructor
  · intro hm
    by_contra! h
    have hh₀ := hm.sub (Int.ModEq.refl (balaCoeff n))
    rw [sub_self] at hh₀
    have H₀ : (balaCoeff (n+d) - balaCoeff n) ≡ 0 [ZMOD (2:ℕ)^(s+2)] :=
      hh₀.of_dvd (D (s+2) r (by omega))
    have hh := Int.modEq_zero_iff_dvd.mp (H'.symm.trans H₀)
    have hnat : (2:ℕ)^(s+2) ∣ 2^(s+1) := by exact_mod_cast hh
    have hh' := Nat.le_of_dvd (show 0 < (2:ℕ)^(s+1) by positivity) hnat
    rw [show s+2=s+1+1 by omega, pow_succ] at hh'
    have hpos : 0 < (2:ℕ)^(s+1) := by positivity
    omega
  · intro h
    have H₁ := H'.of_dvd (D r (s+2) (by omega))
    have H₀ : ((2^(s+1) : ℕ) : ℤ) ≡ 0 [ZMOD (2:ℕ)^r] :=
      Int.modEq_zero_iff_dvd.mpr (D r (s+1) (by omega))
    have hm := (H₁.trans H₀).add (Int.ModEq.refl (balaCoeff n))
    simpa using hm

#print axioms bala_power_two_shift_iff
#print axioms bala_power_two_half
end APEX.PXP.BalaTwoAdicShift
