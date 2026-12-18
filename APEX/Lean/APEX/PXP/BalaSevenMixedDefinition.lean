import APEX.PXP.BalaGaussianModes
import APEX.PXP.HurwitzNaturality
import Mathlib.Algebra.QuadraticAlgebra.Basic

namespace APEX.PXP.SevenProjection
open AddMonoidAlgebra APEX.PXP.BalaGaussianModes

abbrev K7 := QuadraticAlgebra (ZMod 7) (-1) 0
abbrev M7 := ZMod 49 × ZMod 49
abbrev G49 := QuadraticAlgebra (ZMod 49) (-1) 0
def coords49 (x : G49) : M7 := (x.re,x.im)

noncomputable def num49 : AddMonoidAlgebra K7 M7 :=
  ∑ j, single (coords49 (numB QuadraticAlgebra.omega j)) (numW 4 QuadraticAlgebra.omega j)
noncomputable def den49 : AddMonoidAlgebra K7 M7 :=
  ∑ j, single (coords49 (denB QuadraticAlgebra.omega j)) (denW 4 j)

noncomputable def test49 (k : ℕ) (u : M7) : K7 := by
  classical
  exact if u.1.val%7=0 ∧ u.2.val%7=0 then (⟨(u.1.val/7 : ℕ),(u.2.val/7 : ℕ)⟩ : K7)^k else 0
end APEX.PXP.SevenProjection
