import APEX.PXP.BalaGaussianModes

namespace APEX.PXP.BalaTwoAdicRec
open Finset APEX.PXP.BalaGaussianModes
open scoped BigOperators

theorem reflected_rec (n : ℕ) :
    balaCoeff n = 1 + ∑ j ∈ range n, 2 * (-4) ^ j *
      ((4*n+3).choose (4*(j+1)) : ℤ) * balaCoeff (n-(j+1)) := by
  have H := balaCoeff_rec n
  rw [← sum_range_reflect] at H
  have HH : (∑ j ∈ range n, ((4*n+3).choose (4*(n-1-j)+3) : ℤ) *
      (-4)^(n-(n-1-j)) * balaCoeff (n-1-j)) =
    -2 * ∑ j ∈ range n, 2*(-4)^j * ((4*n+3).choose (4*(j+1)) : ℤ) *
      balaCoeff (n-(j+1)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have Hlt := mem_range.mp hj
    rw [show n-(n-1-j)=j+1 by omega, pow_succ,
      Nat.choose_symm_of_eq_add (show 4*n+3 = 4*(n-1-j)+3+4*(j+1) by omega),
      show n-1-j=n-(j+1) by omega]
    ring
  rw [HH] at H
  linarith

theorem coeff_odd (n : ℕ) :
    ∃ z : ℤ, balaCoeff n = 1+2*z := by
  refine ⟨∑ j ∈ range n, (-4)^j * ((4*n+3).choose (4*(j+1)) : ℤ) *
    balaCoeff (n-(j+1)), ?_⟩
  rw [reflected_rec n, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

#print axioms reflected_rec
#print axioms coeff_odd
end APEX.PXP.BalaTwoAdicRec
