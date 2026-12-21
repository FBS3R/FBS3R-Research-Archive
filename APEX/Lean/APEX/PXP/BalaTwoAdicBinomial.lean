import APEX.PXP.BalaGaussianModes
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace APEX.PXP.BalaTwoAdicBinomial

open Finset
open scoped BigOperators

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Absorb the two-part of the bottom index into a dyadic weight. -/
theorem dvd_weighted_choose (a b k i : ℕ) (hk : 2^a ∣ k)
    (hi : 0 < i) (hib : i < 2^(b+1)) :
    2^a ∣ 2^b * k.choose i := by
  by_cases hc : k.choose i = 0
  · simp [hc]
  have hw : 2^a ∣ i * k.choose i := by
    have H := Nat.add_one_mul_choose_eq (k-1) (i-1)
    have hkn : k ≠ 0 := by
      intro h; subst k
      simp [Nat.choose_eq_zero_of_lt hi] at hc
    rw [show k-1+1=k by omega, show i-1+1=i by omega, mul_comm (k.choose i)] at H
    exact H ▸ dvd_mul_of_dvd_left hk _
  have hv : multiplicity (2:ℕ) i ≤ b := by
    by_contra! h
    have H := (Nat.pow_dvd_iff_le_multiplicity (by decide : (2:ℕ) ≠ 1) hi.ne').2
      (show b+1 ≤ multiplicity (2:ℕ) i by omega)
    exact (not_le_of_gt hib) (Nat.le_of_dvd hi H)
  have he := (Nat.pow_dvd_iff_le_multiplicity (by decide : (2:ℕ) ≠ 1)
    (Nat.mul_ne_zero hi.ne' hc)).mp hw
  rw [Nat.multiplicity_mul hi.ne' hc] at he
  apply (Nat.pow_dvd_iff_le_multiplicity (by decide : (2:ℕ) ≠ 1)
    (Nat.mul_ne_zero (by positivity) hc)).mpr
  rw [Nat.multiplicity_mul (by positivity : (2:ℕ)^b ≠ 0) hc, Nat.multiplicity_prime_pow]
  omega

private theorem index_bound (j : ℕ) (hj : 2 ≤ j) :
    4*j < 2^(2*j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(2+(k+1)) = 2*(2+k)+2 by omega, pow_add]
    norm_num
    omega

private theorem choose4_value (t : ℕ) (ht : 0 < t) :
    (4*t).choose 4 = t * (4*t-1).choose 3 := by
  have H := Nat.add_one_mul_choose_eq (4*t-1) 3
  rw [show 4*t-1+1=4*t by omega] at H
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by nlinarith only [H])

private theorem choose3_odd (t : ℕ) (ht : 0 < t) :
    (4*t-1).choose 3 % 2 = 1 := by
  have E := Nat.add_one_mul_choose_eq (4*t-2) 2
  rw [show 4*t-2+1=4*t-1 by omega, Nat.choose_two_right,
    show 4*t-2=2*(2*t-1) by omega] at E
  have hdiv : 2*(2*t-1)*(2*(2*t-1)-1)/2 = (2*t-1)*(2*(2*t-1)-1) := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [hdiv] at E
  have h1 : Odd (4*t-1) := ⟨2*t-1, by omega⟩
  have h2 : Odd (2*t-1) := ⟨t-1, by omega⟩
  have h3 : Odd (2*(2*t-1)-1) := ⟨2*t-2, by omega⟩
  have H := h1.mul (h2.mul h3)
  rw [E] at H
  exact Nat.odd_iff.mp (Nat.odd_mul.mp H).1

private theorem choose4_half (s : ℕ) :
    (2 * ((4*2^s).choose 4 : ZMod (4*2^s))) = (2*2^s : ℕ) := by
  have H := choose3_odd (2^s) (by positivity)
  have Hex : (4*2^s-1).choose 3 = 1+2*(((4*2^s-1).choose 3)/2) := by omega
  have hz : ((4*2^s : ℕ) : ZMod (4*2^s)) = 0 := ZMod.natCast_self _
  rw [choose4_value _ (by positivity), Hex]
  push_cast at hz ⊢
  linear_combination (↑(((4 * 2 ^ s - 1).choose 3) / 2 : ℕ) : ZMod (4*2^s)) * hz

private theorem weighted_choose_cast_zero (s b i : ℕ) (hi : 0 < i) (hib : i < 2^(b+1)) :
    (2:ZMod (4*2^s))^b * ((4*2^s).choose i : ZMod (4*2^s)) = 0 := by
  have eq : 2^(s+2) = 4*2^s := by rw [pow_add]; norm_num; ring
  have H := dvd_weighted_choose (s+2) b (4*2^s) i (eq ▸ dvd_refl _) hi hib
  rw [eq] at H
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    (ZMod.natCast_eq_zero_iff _ _).mpr H

/-- All weighted terms except the first shell vanish in the comparison. -/
theorem weighted_vandermonde_higher (s N j : ℕ) (hj : 2 ≤ j) :
    (2:ZMod (4*2^s))^(2*j-1) * ((4*2^s+N).choose (4*j) : ZMod (4*2^s)) =
    (2:ZMod (4*2^s))^(2*j-1) * (N.choose (4*j) : ZMod (4*2^s)) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum,
    mul_sum, sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.one_mul, Nat.sub_zero]
  have H : (∑ i ∈ range (4*j), (2:ZMod (4*2^s))^(2*j-1) *
      (((4*2^s).choose (i+1) * N.choose (4*j-(i+1)) : ℕ) : ZMod (4*2^s))) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hh := weighted_choose_cast_zero s (2*j-1) (i+1) (by omega)
      (by have := index_bound j hj; have := mem_range.mp hi
          rw [show 2*j-1+1=2*j by omega]; omega)
    rw [Nat.cast_mul, ← mul_assoc, hh, zero_mul]
  rw [H, zero_add]

/-- At the first shell, exactly the half-modulus survives, uniformly in N. -/
theorem weighted_vandermonde_first (s N : ℕ) :
    (2:ZMod (4*2^s)) * ((4*2^s+N).choose 4 : ZMod (4*2^s)) =
    2 * (N.choose 4 : ZMod (4*2^s)) + (2*2^s : ℕ) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum,
    mul_sum, sum_range_succ', sum_range_succ]
  simp only [Nat.choose_zero_right, Nat.one_mul, Nat.sub_zero]
  have hsmall : (∑ i ∈ range 3, (2:ZMod (4*2^s)) *
      ↑((4*2^s).choose (i+1) * N.choose (4-(i+1)))) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hh := weighted_choose_cast_zero s 1 (i+1) (by omega)
      (by have := mem_range.mp hi; norm_num; omega)
    rw [pow_one] at hh
    rw [Nat.cast_mul, ← mul_assoc, hh, zero_mul]
  rw [hsmall]
  norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.choose_zero_right, Nat.mul_one, zero_add]
  rw [choose4_half, add_comm]

#print axioms dvd_weighted_choose
#print axioms weighted_vandermonde_higher
#print axioms weighted_vandermonde_first

end APEX.PXP.BalaTwoAdicBinomial
