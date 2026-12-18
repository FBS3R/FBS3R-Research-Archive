import APEX.PXP.HurwitzGroupAlgebra
import Mathlib.Algebra.MonoidAlgebra.MapDomain

namespace APEX.PXP.HurwitzGroupAlgebra
open AddMonoidAlgebra

noncomputable def pushModes {R S A B : Type*} [CommSemiring R] [CommSemiring S]
    [AddMonoid A] [AddMonoid B] (f : R →+* S) (g : A →+ B) :
    AddMonoidAlgebra R A →+* AddMonoidAlgebra S B :=
  (AddMonoidAlgebra.mapDomainRingHom S g).comp (AddMonoidAlgebra.mapRingHom A f)

@[simp] theorem pushModes_single {R S A B : Type*} [CommSemiring R] [CommSemiring S]
    [AddMonoid A] [AddMonoid B] (f : R →+* S) (g : A →+ B) (a : A) (r : R) :
    pushModes f g (single a r) = single (g a) (f r) := by
  simp [pushModes, AddMonoidAlgebra.mapDomainRingHom]

theorem series_pushModes {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (u : AddMonoidAlgebra R R) (n : ℕ) :
    series (pushModes f f.toAddMonoidHom u) n = f (series u n) := by
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => simp [series]
  | add a b ha hb => simpa [series, map_add] using congrArg₂ (· + ·) ha hb
  | single a c => simp

theorem inverse_pushModes {R S A B : Type*} [CommSemiring R] [CommSemiring S]
    [AddCommMonoid A] [AddCommMonoid B]
    (f : R →+* S) (g : A →+ B) (d e E : AddMonoidAlgebra R A)
    (h : e*d=1) (E' : AddMonoidAlgebra S B) (h' : E' * pushModes f g d = 1) :
    pushModes f g (E*e) = pushModes f g E * E' := by
  have K : pushModes f g e * pushModes f g d = 1 := by
    simpa only [map_mul,map_one] using congrArg (pushModes f g) h
  have L : pushModes f g e = E' := by
    calc
      _ = pushModes f g e * (E' * pushModes f g d) := by rw [h',mul_one]
      _ = E' * (pushModes f g e * pushModes f g d) := by ac_rfl
      _ = E' := by rw [K,mul_one]
  rw [map_mul,L]

noncomputable def pairModes {R A : Type*} [CommSemiring R] (χ : A → R) :
    AddMonoidAlgebra R A →+ R :=
  (Finsupp.liftAddHom (fun a => AddMonoidHom.mulRight (χ a))).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

@[simp] theorem pairModes_single {R A : Type*} [CommSemiring R] (χ : A → R) (a : A) (c : R) :
    pairModes χ (single a c) = c * χ a := by
  simp [pairModes]

theorem pairModes_push {R S A B : Type*} [CommSemiring R] [CommSemiring S]
    [AddMonoid A] [AddMonoid B] (f : R →+* S) (g : A →+ B)
    (χ : A → R) (ψ : B → S) (h : ∀ a, ψ (g a) = f (χ a))
    (u : AddMonoidAlgebra R A) :
    pairModes ψ (pushModes f g u) = f (pairModes χ u) := by
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simpa only [map_add] using congrArg₂ (· + ·) ha hb
  | single a c => simp [h]

#print axioms series_pushModes
#print axioms inverse_pushModes
#print axioms pairModes_push
end APEX.PXP.HurwitzGroupAlgebra
