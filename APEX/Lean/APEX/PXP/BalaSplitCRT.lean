import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

namespace APEX.PXP.BalaSplitCRT
open QuadraticAlgebra
variable {R : Type*} [CommRing R]
abbrev G := QuadraticAlgebra R (-1) 0

def eval (i : R) (hi : i^2 = -1) : G (R:=R) →+* R where
  toFun z := z.re + i*z.im
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp [mul_add]; ring
  map_mul' x y := by
    have H : i*i = -1 := by rwa [pow_two] at hi
    simp only [re_mul, im_mul]
    linear_combination -(x.im*y.im)*H

/-- CRT decomposition over any commutative ring in which 2 is
invertible and a scalar square root of -1 is given. -/
def split (h i : R) (hh : 2*h = 1) (hi : i^2 = -1) : G (R:=R) ≃+* (R × R) := by
  let ep := eval i hi
  let em := eval (-i) (by rwa [neg_sq])
  let f : G (R:=R) →+* R × R := ep.prod em
  have H : i*i = -1 := by rwa [pow_two] at hi
  exact
    { f with
      invFun := fun u => ⟨h*(u.1+u.2),h*i*(u.2-u.1)⟩
      left_inv := by
        intro z
        ext
        · change h*((z.re+i*z.im)+(z.re+(-i)*z.im))=z.re
          linear_combination z.re * hh
        · change h*i*((z.re+(-i)*z.im)-(z.re+i*z.im))=z.im
          calc
            _ = -(2*h)*(i*i)*z.im := by ring
            _ = _ := by rw [H,hh]; ring
      right_inv := by
        rintro ⟨u,v⟩
        apply Prod.ext
        · change h*(u+v)+i*(h*i*(v-u))=u
          calc
            _ = h*(u+v)+h*(i*i)*(v-u) := by ring
            _ = _ := by rw [H]; linear_combination u*hh
        · change h*(u+v)+(-i)*(h*i*(v-u))=v
          calc
            _ = h*(u+v)-h*(i*i)*(v-u) := by ring
            _ = _ := by rw [H]; linear_combination v*hh }

/-- The two CRT residue classes detect invertibility independently. -/
theorem split_isUnit (h i : R) (hh : 2*h = 1) (hi : i^2 = -1) (z : G (R:=R)) :
    IsUnit z ↔ IsUnit ((split h i hh hi z).1) ∧ IsUnit ((split h i hh hi z).2) := by
  rw [← Prod.isUnit_iff]
  constructor
  · intro H
    exact H.map (split h i hh hi).toRingHom
  · intro H
    have H' := H.map (split h i hh hi).symm.toRingHom
    change IsUnit ((split h i hh hi).symm ((split h i hh hi) z)) at H'
    rwa [RingEquiv.symm_apply_apply] at H'

/-- A nonzero nonunit already occurs over a nontrivial split residue field. -/
theorem split_nonzero_nonunit [Nontrivial R] (i : R) (hi : i^2 = -1) :
    (⟨1,i⟩ : G (R:=R)) ≠ 0 ∧ ¬ IsUnit (⟨1,i⟩ : G (R:=R)) := by
  constructor
  · intro h
    exact one_ne_zero (congrArg QuadraticAlgebra.re h)
  · intro h
    have H := h.map (eval i hi)
    have E : eval i hi (⟨1,i⟩ : G (R:=R)) = 0 := by
      change 1 + i*i = 0
      rw [← pow_two,hi,add_neg_cancel]
    rw [E] at H
    exact not_isUnit_zero H

#print axioms split
#print axioms split_isUnit
#print axioms split_nonzero_nonunit
end APEX.PXP.BalaSplitCRT
