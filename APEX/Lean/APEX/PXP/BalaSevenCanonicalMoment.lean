import APEX.PXP.BalaSevenCanonicalSparse
import APEX.PXP.BalaSevenPruning

namespace APEX.PXP.SevenExactPreperiod
open APEX.PXP.HurwitzGroupAlgebra
open APEX.PXP.SevenProjection
open APEX.PXP.SevenSparseCertificate
open APEX.PXP.SevenCanonicalSparse

theorem cut7_eq_test49 (k : ℕ) : cut7 k = test49 k := by
  funext u
  unfold cut7 test49 phase7 onNil
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem reduced_moment_nonzero (j : ℕ) (hj : j < 12) :
    evalMix (4*j+3) mixedCalc ≠ 0 := by
  have H : evalMix (4*j+3) mixedCalc ∈
      ([6,6,1,1,4,6,5,3,3,2,1,4] : List G7) := by
    rw [← evaluated_mix]
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  have Hnz : (0 : G7) ∉ ([6,6,1,1,4,6,5,3,3,2,1,4] : List G7) := by decide
  intro h
  exact Hnz (h ▸ H)

theorem canonical_moment_nonzero (n : ℕ) :
    pairModes (test49 (4*n+3)) (num49*den49^48) ≠ 0 := by
  rw [test49_classes,← unprunedMix_exact,← cut7_eq_test49]
  change pairModes (cut7 (4*(n%12)+3)) (enc (raw7 d6Sch d6Sch)) ≠ 0
  rw [← evaluated_raw_eq]
  exact reduced_moment_nonzero (n%12) (Nat.mod_lt n (by decide))

#print axioms reduced_moment_nonzero
#print axioms canonical_moment_nonzero
end APEX.PXP.SevenExactPreperiod
