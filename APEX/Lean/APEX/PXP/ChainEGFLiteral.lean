/-
# The chain EGF conjecture as literally stated is false

`APEX/Audit/OPEN_PROBLEMS.json`, entry `PXP-top-EGF`, states
  `∑_{m ≥ 1} #chains_m s^m / m! = 2s sinh(s/2) cos(s/2) / (cosh(s/2) cos(s/2) - sinh(s/2) sin(s/2))`.
Here both sides are formal power series over `ℚ` (`sinh, cosh` built from `PowerSeries.exp`,
`sin, cos` from Mathlib, `s/2` via `rescale (1/2)`, the quotient via the inverse of the
denominator, whose constant term is `1`).

* `literal_conjecture_false`: the two sides differ (coefficient of `s¹`: the left side is
  `chainCount 1 = 2`, the right side is `0` because the numerator is divisible by `s²`).

The intended identity has `s^{2m}/(2m)!` instead of `s^m/m!`; see `APEX.PXP.ChainEGF`
(`chainCount_eq_two_mul_u`, `recurrence_upto_15`) and the report for its status.
-/
import APEX.PXP.TopCoefficient
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Inverse

namespace APEX.PXP.ChainEGF

open PowerSeries APEX.PXP.TopCoefficient

/-- `cosh(s/2)`. -/
noncomputable def coshH : ℚ⟦X⟧ := C (1 / 2 : ℚ) * (rescale (1 / 2 : ℚ) (exp ℚ) + rescale (-1 / 2 : ℚ) (exp ℚ))
/-- `sinh(s/2)`. -/
noncomputable def sinhH : ℚ⟦X⟧ := C (1 / 2 : ℚ) * (rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-1 / 2 : ℚ) (exp ℚ))
/-- `cos(s/2)`. -/
noncomputable def cosH : ℚ⟦X⟧ := rescale (1 / 2 : ℚ) (cos ℚ)
/-- `sin(s/2)`. -/
noncomputable def sinH : ℚ⟦X⟧ := rescale (1 / 2 : ℚ) (sin ℚ)

/-- Denominator `cosh(s/2) cos(s/2) - sinh(s/2) sin(s/2)`. -/
noncomputable def egfDen : ℚ⟦X⟧ := coshH * cosH - sinhH * sinH
/-- Numerator `2 s sinh(s/2) cos(s/2)`. -/
noncomputable def egfNum : ℚ⟦X⟧ := C (2 : ℚ) * X * sinhH * cosH

/-- The conjectured closed form. -/
noncomputable def egfRHS : ℚ⟦X⟧ := egfNum * egfDen⁻¹

lemma constantCoeff_rescale' (a : ℚ) (f : ℚ⟦X⟧) : constantCoeff (rescale a f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

lemma constantCoeff_sinhH : constantCoeff sinhH = 0 := by
  simp [sinhH, constantCoeff_rescale', constantCoeff_exp]

lemma constantCoeff_coshH : constantCoeff coshH = 1 := by
  simp [coshH, constantCoeff_rescale', constantCoeff_exp]; norm_num

lemma constantCoeff_cosH : constantCoeff cosH = 1 := by
  rw [cosH, constantCoeff_rescale', ← coeff_zero_eq_constantCoeff_apply, cos, coeff_mk]
  simp

lemma constantCoeff_sinH : constantCoeff sinH = 0 := by
  rw [sinH, constantCoeff_rescale', ← coeff_zero_eq_constantCoeff_apply, sin, coeff_mk]
  simp

/-- The denominator has constant term `1`, so the quotient is a genuine power series. -/
lemma constantCoeff_egfDen : constantCoeff egfDen = 1 := by
  simp [egfDen, constantCoeff_coshH, constantCoeff_cosH, constantCoeff_sinhH, constantCoeff_sinH]

lemma egfRHS_mul_den : egfRHS * egfDen = egfNum := by
  rw [egfRHS, mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_egfDen]; norm_num),
    mul_one]

lemma coeff_zero_egfNum : coeff 0 egfNum = 0 := by
  simp [egfNum, coeff_zero_eq_constantCoeff_apply]

lemma coeff_one_egfNum : coeff 1 egfNum = 0 := by
  have : egfNum = X * (C (2 : ℚ) * sinhH * cosH) := by unfold egfNum; ring
  rw [this, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  simp [constantCoeff_sinhH]

lemma coeff_one_egfRHS : coeff 1 egfRHS = 0 := by
  rw [egfRHS, coeff_mul, Finset.Nat.antidiagonal_succ]
  simp [coeff_zero_egfNum, coeff_one_egfNum]

/-- The left side of the conjecture as literally stated: `∑ #chains_m s^m / m!`. -/
noncomputable def literalLHS : ℚ⟦X⟧ := mk fun m => (chainCount m : ℚ) / (m.factorial : ℚ)

/-- **The conjecture as literally stated (with `s^m/m!`) is false.** -/
theorem literal_conjecture_false : literalLHS ≠ egfRHS := by
  intro h
  have h1 := congrArg (coeff 1) h
  rw [coeff_one_egfRHS, literalLHS, coeff_mk, chainCount_one] at h1
  norm_num at h1

end APEX.PXP.ChainEGF

