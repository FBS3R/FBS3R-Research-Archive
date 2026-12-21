import APEX.PXP.BalaSevenMixedDefinition
import APEX.PXP.BalaSevenSparseCertificate
import APEX.PXP.BalaSevenMomentClasses

namespace APEX.PXP.SevenCanonicalSparse
open Finset AddMonoidAlgebra
open APEX.PXP.SevenProjection APEX.PXP.SevenSparseCertificate
open APEX.PXP.HurwitzGroupAlgebra APEX.PXP.BalaGaussianModes

theorem enc_ofFn {A R : Type*} [AddCommMonoid A] [CommRing R] {n : ℕ}
    (xs : Fin n → A × R) :
    enc (List.ofFn xs) = ∑ j, single (xs j).1 (xs j).2 := by
  induction n with
  | zero => simp [List.ofFn_zero,enc]
  | succ n ih => rw [List.ofFn_succ, Fin.sum_univ_succ, enc, ih]

def denFn (j : Fin 5) : M49 × K7 :=
  (coords49 (denB QuadraticAlgebra.omega j), denW 4 j)

def numFn (j : Fin 4) : M49 × K7 :=
  (coords49 (numB QuadraticAlgebra.omega j), numW 4 QuadraticAlgebra.omega j)

theorem den_modes : den49 = enc (d7.map toG) := by
  rw [← (show List.ofFn denFn = d7.map toG by decide), enc_ofFn]
  rfl

theorem num_modes : num49 = enc f7 := by
  rw [← (show List.ofFn numFn = f7 by decide), enc_ofFn]
  rfl

noncomputable def liftScalars : AddMonoidAlgebra (ZMod 7) M49 →+* AddMonoidAlgebra K7 M49 :=
  pushModes (algebraMap (ZMod 7) K7) (AddMonoidHom.id M49)

theorem liftScalars_enc (xs : List (M49 × ZMod 7)) :
    liftScalars (enc xs) = enc (xs.map toG) := by
  induction xs with
  | nil => simp [enc]
  | cons x xs ih =>
    obtain ⟨a,r⟩ := x
    simp only [enc,List.map_cons,map_add,ih]
    congr 1
    change pushModes (algebraMap (ZMod 7) K7) (AddMonoidHom.id M49) (single a r) = _
    rw [pushModes_single]
    rfl

def unprunedMix : List (M49 × K7) :=
  conv f7 ((conv d6Sch (d6Sch.map fun (a,r) => (7 • a,r))).map toG)

theorem unprunedMix_exact : enc unprunedMix = num49 * den49^48 := by
  rw [unprunedMix, enc_conv, ← num_modes, ← liftScalars_enc]
  have H6 : (enc d7)^6 = enc d6Sch := (enc_sparsePow _ _).symm
  rw [← enc_zmod7_exp48 d6Sch (enc d7) H6, map_pow, liftScalars_enc, ← den_modes]

theorem test49_classes (n : ℕ) :
    test49 (4*n+3) = test49 (4*(n%12)+3) := by
  funext u
  unfold test49
  split_ifs
  · exact SevenMomentClasses.momentPower_reduces n _
  · rfl

#print axioms den_modes
#print axioms num_modes
#print axioms unprunedMix_exact
#print axioms test49_classes
end APEX.PXP.SevenCanonicalSparse
