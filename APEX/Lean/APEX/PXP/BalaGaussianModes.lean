import APEX.PXP.HurwitzGroupAlgebra
import APEX.PXP.TwoUpTwoDown
import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.QuadraticAlgebra.Basic
namespace APEX.PXP.BalaGaussianModes

open scoped BigOperators
open APEX.PXP.HurwitzModes APEX.PXP.HurwitzGroupAlgebra
open Finset

variable {R : Type*} [CommRing R]

def denW (h : R) : Fin 5 → R := ![h, h^3, h^3, h^3, h^3]
def denB (i : R) : Fin 5 → R := ![0, 1+i, -(1+i), i*(1+i), (-i)*(1+i)]
def numW (h i : R) : Fin 4 → R := ![h^2, -h^2, h^2*i, -(h^2*i)]
def numB (i : R) : Fin 4 → R := ![1, -1, i, -i]

private theorem denW_sum (h : R) (hh : 2*h = 1) : ∑ j, denW h j = 1 := by
  simp [Fin.sum_univ_succ, denW]
  linear_combination (2*h^2+h+1) * hh

private theorem i4 (i : R) (hi : i^2 = -1) : i^4 = 1 := by
  rw [show i^4 = (i^2)^2 by ring, hi]; ring

private theorem base4 (i : R) (hi : i^2 = -1) : (1+i)^4 = -4 := by
  linear_combination (i^2+4*i+5) * hi

private theorem rootSums (i : R) (hi : i^2 = -1) (k r : ℕ) (hr : r < 4) :
    (1:R) + (-1)^(4*k+r) + i^(4*k+r) + (-i)^(4*k+r) =
      if r = 0 then 4 else 0 := by
  have hn : (-i)^4 = 1 := by simpa only [neg_pow, show (-1:R)^4 = 1 by ring, one_mul] using i4 i hi
  simp only [pow_add, pow_mul, i4 i hi, hn, show (-1:R)^4 = 1 by ring, one_pow, one_mul]
  have hi3 : i^3 = -i := by rw [pow_succ, hi]; ring
  have hn2 : (-i)^2 = -1 := by simpa only [neg_sq] using hi
  have hn3 : (-i)^3 = i := by rw [pow_succ, hn2]; ring
  interval_cases r <;> simp [hi, hi3, hn2, hn3] <;> ring

private theorem denom_at (h i : R) (hh : 2*h = 1) (hi : i^2 = -1)
    (k r : ℕ) (hr : r < 4) :
    expand (denW h) (denB i) (4*k+r) =
      if r = 0 then if k = 0 then 1 else h * (-4)^k else 0 := by
  have H := rootSums i hi k r hr
  have he : expand (denW h) (denB i) (4*k+r) =
      h * (0:R)^(4*k+r) +
      h^3 * (1+i)^(4*k+r) * (1 + (-1)^(4*k+r) + i^(4*k+r) + (-i)^(4*k+r)) := by
    simp only [expand, Fin.sum_univ_succ, Fin.sum_univ_zero, denW, denB, Matrix.cons_val_zero,
      Matrix.cons_val_succ, add_zero]
    rw [show -(1+i) = (-1)*(1+i) by ring, mul_pow, mul_pow, mul_pow]
    ring
  rw [he, H]
  by_cases hr0 : r = 0
  · subst r
    simp only [Nat.add_zero, ite_true]
    by_cases hk : k = 0
    · subst k
      simp only [Nat.mul_zero, pow_zero, mul_one, ite_true]
      linear_combination (2*h^2+h+1) * hh
    · rw [zero_pow (by omega), mul_zero, zero_add, ite_eq_right hk, pow_mul, base4 i hi]
      linear_combination (2*h^2+h)*((-4:R)^k)*hh
  · simp only [ite_eq_right hr0, zero_pow (show 4*k+r ≠ 0 by omega), mul_zero, zero_add]

private theorem numerator_at (h i : R) (hh : 2*h = 1) (hi : i^2 = -1)
    (k r : ℕ) (hr : r < 4) :
    expand (numW h i) (numB i) (4*k+r) = if r = 3 then 1 else 0 := by
  have hn : (-i)^4 = 1 := by simpa only [neg_pow, show (-1:R)^4 = 1 by ring, one_mul] using i4 i hi
  have hi3 : i^3 = -i := by rw [pow_succ, hi]; ring
  have hn2 : (-i)^2 = -1 := by simpa only [neg_sq] using hi
  have hn3 : (-i)^3 = i := by rw [pow_succ, hn2]; ring
  simp only [expand, Fin.sum_univ_succ, Fin.sum_univ_zero, numW, numB, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, one_pow, pow_add, pow_mul, i4 i hi, hn,
    show (-1:R)^4 = 1 by ring, one_pow, one_mul]
  interval_cases r <;> simp [hi, hi3, hn2, hn3] <;>
    first | (linear_combination 2*h^2*hi) | linear_combination (2*h+1)*hh - 2*h^2*hi

private theorem denominator_sub (h i : R) (hh : 2*h = 1) (hi : i^2 = -1)
    (n k a : ℕ) (hk : k ≤ n) (ha : a ≤ 3) :
    expand (denW h) (denB i) (4*n+3-(4*k+a)) =
      if a = 3 then if k = n then 1 else h*(-4)^(n-k) else 0 := by
  rw [show 4*n+3-(4*k+a) = 4*(n-k)+(3-a) by omega,
      denom_at h i hh hi _ _ (by omega)]
  simp only [show (3-a=0) ↔ a=3 by omega, show (n-k=0) ↔ k=n by omega]

/-- At the index 4n+3, the convolution equation of the finite Gaussian mode
quotient is exactly the integer recurrence defining the Bala coefficients. -/
theorem gaussian_quotient_rec (h i : R) (hh : 2*h = 1) (hi : i^2 = -1)
    (q : ℕ → R)
    (hq : ∀ n, convolution q (expand (denW h) (denB i)) n =
      expand (numW h i) (numB i) n)
    (n : ℕ) :
    2 * q (4*n+3) + ∑ k ∈ range n, ((4*n+3).choose (4*k+3) : R) *
      (-4)^(n-k) * q (4*k+3) = 2 := by
  let s := fun j => ((4*n+3).choose j : R) * q j *
    expand (denW h) (denB i) (4*n+3-j)
  have H := hq (4*n+3)
  rw [numerator_at h i hh hi n 3 (by decide), ite_eq_left (show 3 = 3 from rfl)] at H
  change (∑ j ∈ range (4*n+3+1), s j) = 1 at H
  rw [show 4*n+3+1=4*(n+1) by omega, TwoUpTwoDown.blocks] at H
  have Hk (k : ℕ) (hk : k ∈ range (n+1)) :
      s (4*k) + s (4*k+1) + s (4*k+2) + s (4*k+3) =
        ((4*n+3).choose (4*k+3) : R) * q (4*k+3) *
          (if k=n then 1 else h*(-4)^(n-k)) := by
    have Hle : k ≤ n := by have := mem_range.mp hk; omega
    dsimp only [s]
    conv_lhs =>
      arg 1
      arg 1
      arg 1
      arg 2
      rw [show 4*k = 4*k+0 by omega, denominator_sub h i hh hi n k 0 Hle (by decide)]
    rw [denominator_sub h i hh hi n k 1 Hle (by decide),
      denominator_sub h i hh hi n k 2 Hle (by decide),
      denominator_sub h i hh hi n k 3 Hle (by decide)]
    norm_num
  rw [sum_congr rfl Hk, sum_range_succ] at H
  simp only [ite_true, Nat.choose_self, Nat.cast_one, one_mul, mul_one] at H
  have HS : (∑ k ∈ range n, ((4*n+3).choose (4*k+3) : R) *
      q (4*k+3) * (if k=n then 1 else h*(-4)^(n-k))) =
      h * ∑ k ∈ range n, ((4*n+3).choose (4*k+3) : R) *
        (-4)^(n-k) * q (4*k+3) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [ite_eq_right (Nat.ne_of_lt (mem_range.mp hk))]
    ring
  rw [HS] at H
  linear_combination 2*H - (∑ k ∈ range n, ((4*n+3).choose (4*k+3) : R) *
        (-4)^(n-k) * q (4*k+3))*hh

/-- The integral coefficient of the existing EGF, not a second recurrence. -/
noncomputable def balaCoeff (n : ℕ) : ℤ := Classical.choose (TwoUpTwoDown.bala_mod_1000 n)

theorem balaCoeff_eq (n : ℕ) :
    TwoUpTwoDown.seq TwoUpTwoDown.udEGF n = (balaCoeff n : ℚ) :=
  (Classical.choose_spec (TwoUpTwoDown.bala_mod_1000 n)).1

theorem balaCoeff_rec (n : ℕ) :
    2 * balaCoeff n + ∑ k ∈ range n, ((4*n+3).choose (4*k+3) : ℤ) *
      (-4)^(n-k) * balaCoeff k = 2 := by
  have H := TwoUpTwoDown.ud_rec n
  simp only [balaCoeff_eq] at H
  exact_mod_cast H

theorem bala_gaussian_period [Fintype R] (p r : ℕ) (hp : p.Prime)
    (hz : ((p^r : ℕ) : R) = 0)
    (h i : R) (hh : 2*h = 1) (hi : i^2 = -1)
    (n : ℕ) (hn : Fintype.card R ≤ 4*n+3) :
    (balaCoeff (n+(Fintype.card R).factorial) : R) = (balaCoeff n : R) := by
  obtain ⟨q, ⟨hq, _⟩, _⟩ := prime_power_quotient_exists p r hp hz
    (denW h) (denB i) (numW h i) (numB i) (denW_sum h hh)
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
  let T := (Fintype.card R).factorial
  have hper (s : ℕ) (hs : Fintype.card R ≤ s) : q (s+T) = q s :=
    prime_power_convolution_period p r hp hz q (denW h) (denB i)
      (numW h i) (numB i) (denW_sum h hh) hq hs
  have hiter (j : ℕ) : q (4*n+3+j*T) = q (4*n+3) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 4*n+3+(j+1)*T = (4*n+3+j*T)+T by ring, hper _ (by omega), ih]
  rw [← he, ← he, show 4*(n+T)+3 = 4*n+3+4*T by ring]
  exact hiter 4

/-- Unconditional modular periodicity of the EGF coefficients at every odd
prime power, with explicit (not generally sharp) bounds. -/
theorem bala_odd_prime_power_period (p r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (n : ℕ) (hn : (p^r)^2 ≤ 4*n+3) :
    balaCoeff (n+((p^r)^2).factorial) ≡ balaCoeff n [ZMOD p^r] := by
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
  have hcop : Nat.Coprime 2 m := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro H
    rcases (Nat.dvd_prime Nat.prime_two).mp H with H1 | H2
    · exact hp.ne_one H1
    · exact hp2 H2
  let f : ZMod m →+* A := algebraMap _ _
  let h : A := f ((2 : ZMod m)⁻¹)
  have hh : 2*h = 1 := by
    change (2 : A) * f ((2 : ZMod m)⁻¹) = 1
    rw [show (2 : A) = f 2 by exact (map_ofNat f 2).symm, ← map_mul]
    simpa [f] using congrArg f (ZMod.coe_mul_inv_eq_one 2 hcop)
  let i : A := QuadraticAlgebra.omega
  have hi : i^2 = -1 := by
    rw [pow_two]
    change QuadraticAlgebra.omega * QuadraticAlgebra.omega = (-1 : A)
    rw [QuadraticAlgebra.omega_mul_omega_eq_mk]
    ext <;> simp [A] <;> rfl
  have H := bala_gaussian_period p r hp hz h i hh hi n (by rw [hc]; exact hn)
  rw [hc] at H
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg QuadraticAlgebra.re H)

#print axioms bala_odd_prime_power_period
#print axioms bala_gaussian_period
#print axioms gaussian_quotient_rec
#print axioms denom_at
#print axioms numerator_at

end APEX.PXP.BalaGaussianModes
