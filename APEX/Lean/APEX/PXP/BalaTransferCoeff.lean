import APEX.PXP.BalaCutTransfer
namespace APEX.PXP.BalaCutTransfer
open PowerSeries
open scoped BigOperators
noncomputable def cutWeight (r n : ℕ) : ℚ :=
  (if n ≠ 0 ∧ n % 4 = r then 1 else 0) / (n.factorial : ℚ)
theorem coeff_A_cutWeight (n : ℕ) : coeff n A = cutWeight 0 n := by
  by_cases hn : n = 0
  · subst n
    simp [cutWeight, coeff_A_zero]
  · simp [cutWeight, hn, coeff_A_nonzero_degree n hn]
theorem coeff_B_cutWeight (n : ℕ) : coeff n B = cutWeight 3 n := by
  by_cases hn : n = 0 <;> simp [cutWeight, hn, coeff_B_pattern]
theorem coeff_C_cutWeight (n : ℕ) : coeff n C₁ = cutWeight 1 n := by
  by_cases hn : n = 0 <;> simp [cutWeight, hn, coeff_C_pattern]
noncomputable def cutConv (r : ℕ) (u : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ p ∈ Finset.antidiagonal n, cutWeight r p.1 * u p.2
theorem firstCut_coefficients_eq_udEGF (x y : ℕ → ℚ)
    (hx : ∀ n, x n = cutWeight 3 n - cutConv 0 x n - cutConv 3 y n)
    (hy : ∀ n, y n = cutWeight 0 n - cutConv 1 x n - cutConv 0 y n) :
    ∀ n, x n = coeff n APEX.PXP.TwoUpTwoDown.udEGF := by
  have H := transfer_eq_udEGF (PowerSeries.mk x) (PowerSeries.mk y) (by
    apply PowerSeries.ext
    intro n
    simpa only [map_sub, coeff_mul, coeff_mk, coeff_A_cutWeight,
      coeff_B_cutWeight, cutConv] using hx n) (by
    apply PowerSeries.ext
    intro n
    simpa only [map_sub, coeff_mul, coeff_mk, coeff_A_cutWeight,
      coeff_C_cutWeight, cutConv] using hy n)
  intro n
  exact (coeff_mk n x).symm.trans (congrArg (coeff n) H)
#print axioms firstCut_coefficients_eq_udEGF
end APEX.PXP.BalaCutTransfer
