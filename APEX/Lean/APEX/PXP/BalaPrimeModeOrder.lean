import APEX.PXP.FiniteModeMinimal
import APEX.PXP.BalaSharpLift

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
namespace APEX.PXP.BalaPrimeModeOrder
open Finset ExactPeriod FiniteModeMinimal BalaExactPeriod BalaGaussianModes

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Collect all four-power frequencies which have the same eigenvalue. -/
def grouped (w : K → K) (a : K) : K :=
  ∑ b : K, if b^4 = a then w b * b^3 else 0

def nonzeroBases : Finset K := (univ : Finset K).erase 0

theorem grouped_zero (w : K → K) : grouped w 0 = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  by_cases h : b^4 = 0
  · have hb : b = 0 := eq_zero_of_pow_eq_zero h
    simp [hb]
  · simp [h]

theorem regroup_fourth_powers (w : K → K) (n : ℕ) :
    modeSum nonzeroBases (grouped w) n =
      ∑ b : K, w b * b^3 * (b^4)^n := by
  have H : modeSum (univ : Finset K) (grouped w) n = modeSum nonzeroBases (grouped w) n := by
    unfold modeSum nonzeroBases
    apply (Finset.sum_subset (erase_subset _ _)
      (fun a _ h => ?_)).symm
    have ha : a = 0 := by simpa using h
    simp [ha, grouped_zero]
  rw [← H]
  simp only [modeSum, grouped, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp

/-- Symbolic order formula for the actual integer Bala coefficients reduced to
any finite field admitting the Gaussian expansion. The grouped weights are those
of the normalized quotient supplied by gaussian_modes_weighted. -/
theorem gaussian_bala_exact_order (p : ℕ) (hp : p.Prime)
    (hz : (p : K) = 0) (h i : K) (hh : 2*h = 1) (hi : i^2 = -1) :
    ∃ w : K → K, (∀ n, (balaCoeff n : K) = modeSum nonzeroBases (grouped w) n) ∧
      ∀ N d, Tail (fun n => (balaCoeff n : K)) N d ↔
        orderLcm nonzeroBases (grouped w) ∣ d := by
  obtain ⟨w, hw⟩ := gaussian_modes_weighted (R := K) p 1 hp (by simpa using hz) h i hh hi
  have hseq (n : ℕ) : (balaCoeff n : K) = modeSum nonzeroBases (grouped w) n := by
    rw [regroup_fourth_powers]
    exact hw n
  refine ⟨w, hseq, fun N d => ?_⟩
  simp only [hseq]
  exact tail_iff_orderLcm_dvd _ _ (by simp [nonzeroBases]) N d

open AddMonoidAlgebra HurwitzGroupAlgebra HurwitzModes

noncomputable def den (h i : K) : AddMonoidAlgebra K K :=
  ∑ j, single (denB i j) (denW h j)

noncomputable def num (h i : K) : AddMonoidAlgebra K K :=
  ∑ j, single (numB i j) (numW h i j)

/-- Explicit weights of the normalized quotient in characteristic p. -/
noncomputable def explicitWeights (p : ℕ) (h i : K) : K → K :=
  (num h i * den h i ^ (p-1)).coeff

theorem explicit_mode_expansion (p : ℕ) [CharP K p] (hp : p.Prime)
    (h i : K) (hh : 2*h = 1) (hi : i^2 = -1) (n : ℕ) :
    (balaCoeff n : K) = modeSum nonzeroBases (grouped (explicitWeights p h i)) n := by
  let d := den h i
  let f := num h i
  let q := series (f * d^(p-1))
  have hd : series d = expand (denW h) (denB i) := by
    funext k
    simp [d, den, series, expand]
  have hf : series f = expand (numW h i) (numB i) := by
    funext k
    simp [f, num, series, expand]
  have hw : ∑ j, denW h j = 1 := by
    simp [Fin.sum_univ_succ, denW]
    linear_combination (2*h^2+h+1) * hh
  have he : d^(p-1) * d = 1 := by
    rw [← pow_succ, show p-1+1=p by have := hp.pos; omega]
    exact normalized_sum_pow_prime p hp _ _ hw
  have hq (k : ℕ) : convolution q (expand (denW h) (denB i)) k =
      expand (numW h i) (numB i) k := by
    rw [← hd, ← hf]
    dsimp only [q]
    rw [← series_mul, mul_assoc, he, mul_one]
  have heq (k : ℕ) : q (4*k+3) = (balaCoeff k : K) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have H := gaussian_quotient_rec h i hh hi q hq k
      have E := congrArg (Int.castRingHom K) (balaCoeff_rec k)
      change ((2 * balaCoeff k + ∑ j ∈ range k, ((4*k+3).choose (4*j+3) : ℤ) *
        (-4)^(k-j) * balaCoeff j : ℤ) : K) = ((2 : ℤ) : K) at E
      push_cast at E
      rw [sum_congr rfl (fun j hj => by rw [ih j (mem_range.mp hj)])] at H
      calc
        q (4*k+3) = h*(2*q (4*k+3)) := by linear_combination -q (4*k+3)*hh
        _ = h*(2*(balaCoeff k : K)) := by rw [add_right_cancel (H.trans E.symm)]
        _ = (balaCoeff k : K) := by linear_combination (balaCoeff k : K)*hh
  rw [← heq, regroup_fourth_powers, show q (4*n+3) = _ from series_expand (f * d^(p-1)) _]
  unfold expand
  refine sum_congr rfl fun b _ => ?_
  simp only [explicitWeights, f, d, id_eq, pow_add, pow_mul]
  ring

open Classical in
/-- Uniform prime-level formula for all odd primes, in the common finite
field of size p^2, without a case split in the output contract. -/
theorem prime_bala_exact_order (p : ℕ) [Fact p.Prime] (h₂ : p ≠ 2) :
    letI : Fintype (GaloisField p 2) := Fintype.ofFinite _
    ∃ h i : GaloisField p 2, 2*h = 1 ∧ i^2 = -1 ∧
      ∀ N d, Tail (oddResidue p) N d ↔
        orderLcm nonzeroBases (grouped (explicitWeights p h i)) ∣ d := by
  classical
  let L := GaloisField p 2
  let _ : Fintype L := Fintype.ofFinite _
  have hp : p.Prime := Fact.out
  let e : ZMod p →+* L := algebraMap _ _
  have hz : (p : L) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg e (ZMod.natCast_self p)
  have hc : Nat.Coprime 2 p := by simpa using prime_pow_coprime_two p 1 hp h₂
  let h : L := e ((2 : ZMod p)⁻¹)
  have hh : 2*h = 1 := by
    dsimp [h]
    simpa only [map_mul, map_natCast, map_ofNat, map_one, Nat.cast_ofNat] using
      congrArg e (ZMod.coe_mul_inv_eq_one 2 hc)
  have hcard : Fintype.card L = p^2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by decide : 2 ≠ 0)
  have hmod : p^2 % 4 ≠ 3 := by
    have H := four_dvd_square_sub_one p hp h₂
    have hpos : 0 < p^2 := pow_pos hp.pos _
    omega
  obtain ⟨i, hi⟩ := (FiniteField.isSquare_neg_one_iff (F := L)).mpr (by rw [hcard]; exact hmod)
  have hi' : i^2 = (-1 : L) := by simpa [pow_two] using hi.symm
  let _ : CharP L p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
  have hw (n : ℕ) := explicit_mode_expansion p hp h i hh hi' n
  refine ⟨h, i, hh, hi', fun N d => Iff.trans ?_ (tail_iff_orderLcm_dvd _ _ (by simp [nonzeroBases]) N d)⟩
  have E (n : ℕ) : e (oddResidue p n) = (balaCoeff n : L) := by
    rw [oddResidue_eq p hc]
    exact map_intCast e _
  constructor
  · intro ht n hn
    simpa only [E, hw] using congrArg e (ht n hn)
  · intro ht n hn
    exact e.injective (by simpa only [E, hw] using ht n hn)

open Classical in
theorem prime_bala_least_period (p : ℕ) [Fact p.Prime] (h₂ : p ≠ 2) :
    letI : Fintype (GaloisField p 2) := Fintype.ofFinite _
    ∃ h i : GaloisField p 2, 2*h = 1 ∧ i^2 = -1 ∧
      leastPeriod p = orderLcm nonzeroBases (grouped (explicitWeights p h i)) ∧
      leastPreperiod p = 0 := by
  classical
  let _ : Fintype (GaloisField p 2) := Fintype.ofFinite _
  obtain ⟨h,i,hh,hi,H⟩ := prime_bala_exact_order p h₂
  have hp : p.Prime := Fact.out
  have hc : Nat.Coprime 2 p := by simpa using prime_pow_coprime_two p 1 hp h₂
  have ht := oddResidue_tail p hc hp.pos
  have hpos : 0 < baseShift p := Nat.factorial_pos _
  let L := orderLcm nonzeroBases (grouped (explicitWeights p h i))
  have hL : Tail (oddResidue p) (baseCutoff p) L := (H _ _).mpr (dvd_refl _)
  have he : leastPeriod p = L := by
    refine Nat.dvd_antisymm ((exactPeriod_dvd_iff ht hpos).mp hL) ?_
    have hl := (mem_periods ht hpos).mp (exactPeriod_mem ht hpos)
    exact (H _ _).mp hl.2.2
  have hzero : Tail (oddResidue p) 0 (baseShift p) := (H _ _).mpr ((H _ _).mp ht)
  exact ⟨h,i,hh,hi,he, Nat.eq_zero_of_le_zero ((exactPreperiod_le_iff ht).mpr hzero)⟩

#print axioms prime_bala_least_period
#print axioms explicit_mode_expansion
#print axioms prime_bala_exact_order
#print axioms regroup_fourth_powers
#print axioms gaussian_bala_exact_order
end APEX.PXP.BalaPrimeModeOrder
