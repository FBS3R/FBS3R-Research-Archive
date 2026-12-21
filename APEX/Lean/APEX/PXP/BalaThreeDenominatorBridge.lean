import APEX.PXP.BalaThreeNilpotentCertificate
import Mathlib.Algebra.MonoidAlgebra.MapDomain

namespace APEX.PXP.ThreeNilpotentCertificate

open AddMonoidAlgebra
abbrev M := ZMod 9 × ZMod 9
abbrev A := AddMonoidAlgebra (ZMod 3) M
noncomputable def enc (L : List M) : A := (L.map (fun x => single x 1)).sum

theorem enc_append (L V : List M) : enc (L ++ V) = enc L + enc V := by
  simp [enc]

theorem enc_translate (x : M) (L : List M) :
    enc (L.map (fun y => x+y)) = single x 1 * enc L := by
  induction L with
  | nil => simp [enc]
  | cons a t ih => simpa [enc, mul_add] using congrArg (single (x+a) 1 + ·) ih

theorem enc_conv (L V : List M) :
    enc (L.flatMap (fun x => V.map (fun y => x+y))) = enc L * enc V := by
  induction L with
  | nil => simp [enc]
  | cons x t ih =>
    rw [List.flatMap_cons,enc_append,enc_translate,ih]
    simp [enc,add_mul]

theorem enc_coeff (L : List M) (a : M) :
    (enc L).coeff a = ((L.filter (· = a)).length : ZMod 3) := by
  induction L with
  | nil => simp [enc]
  | cons x s ih =>
    rw [show enc (x::s) = single x 1 + enc s by rfl]
    change (Finsupp.single x (1 : ZMod 3)) a + (enc s).coeff a = _
    by_cases h : x=a <;> simp [h, ih, add_comm]

theorem char_three_A : (3 : A) = 0 := by
  change ((3 : ℕ) : A) = 0
  rw [AddMonoidAlgebra.natCast_def, ZMod.natCast_self, single_zero]

theorem enc_cube (L : List M) :
    enc L ^ 3 = enc (L.map (fun a => 3 • a)) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : CharP A 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).2 char_three_A
  induction L with
  | nil => simp [enc]
  | cons x t ih =>
    change (single x 1 + enc t)^3 = single (3 • x) 1 + enc (t.map (fun a => 3 • a))
    rw [add_pow_char (p:=3), ih, single_pow, one_pow]

noncomputable def den9 : A := 2 * enc shifts

def conv (L V : List M) : List M := L.flatMap (fun x => V.map (fun y => x+y))

theorem enc_conv' (L V : List M) : enc (conv L V)=enc L*enc V := enc_conv L V

theorem conv_four (L V : List M) :
    conv (conv L L) (conv V V) =
      L.flatMap (fun j => L.flatMap (fun k => V.flatMap (fun l =>
        V.map (fun m => j+k+l+m)))) := by
  simp [conv,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def,add_assoc]

theorem den9_eighth (a b : ZMod 9) : (den9^8).coeff (a,b) = d8 a b := by
  have hh : (2:A)^2=1 := by linear_combination char_three_A
  have he : (2:A)^8=1 := by rw [show (8:ℕ)=2*4 by decide,pow_mul,hh,one_pow]
  unfold den9 d8
  rw [mul_pow,he,one_mul,show (8:ℕ)=2+3*2 by decide,pow_add,pow_mul,enc_cube,
    pow_two,pow_two,← enc_conv',← enc_conv',← enc_conv',enc_coeff,conv_four]
  congr 2

#print axioms enc_conv
#print axioms enc_coeff
#print axioms enc_cube
#print axioms den9_eighth

noncomputable def den9K : AddMonoidAlgebra K M :=
  mapRingHom M (algebraMap (ZMod 3) K) den9

noncomputable def num9K : AddMonoidAlgebra K M :=
  single (1,0) 1 + single (-1,0) (-1) +
    single (0,1) QuadraticAlgebra.omega + single (0,-1) (-QuadraticAlgebra.omega)

theorem den9K_eighth (a b : ZMod 9) :
    (den9K^8).coeff (a,b) = algebraMap (ZMod 3) K (d8 a b) := by
  rw [den9K,← map_pow,coeff_mapRingHom,den9_eighth]

theorem num_den9K_coeff (x y : Fin 3) :
    (num9K*den9K^8).coeff (3*x.val,3*y.val) = nilCoefficient x y := by
  unfold num9K
  simp only [add_mul,coeff_add,Finsupp.add_apply,coeff_single_mul_apply]
  have E₁ (a b : ZMod 9) : -((1,0) : M)+(a,b)=(a-1,b) := by ext <;> simp [sub_eq_add_neg,add_comm]
  have E₂ (a b : ZMod 9) : -((-1,0) : M)+(a,b)=(a+1,b) := by ext <;> simp [add_comm]
  have E₃ (a b : ZMod 9) : -((0,1) : M)+(a,b)=(a,b-1) := by ext <;> simp [sub_eq_add_neg,add_comm]
  have E₄ (a b : ZMod 9) : -((0,-1) : M)+(a,b)=(a,b+1) := by ext <;> simp [add_comm]
  rw [E₁,E₂,E₃,E₄]
  change ((1:K)*((den9K^8).coeff (3*x.val-1,3*y.val)) +
    (-1)*((den9K^8).coeff (3*x.val+1,3*y.val)) +
    QuadraticAlgebra.omega*((den9K^8).coeff (3*x.val,3*y.val-1)) +
    (-QuadraticAlgebra.omega)*((den9K^8).coeff (3*x.val,3*y.val+1))) = _
  simp only [den9K_eighth]
  ext <;> simp [nilCoefficient, coeff3] <;> ring

theorem den9_ninth : den9^9 = 1 := by
  have ht : (2:A)^9=2 := by
    have hh : (2:A)^2=1 := by linear_combination char_three_A
    calc
      _ = ((2:A)^2)^4*2 := by ring
      _ = _ := by rw [hh,one_pow,one_mul]
  have hq : (shifts.map (fun x : M => 3 • x)).map (fun x : M => 3 • x) =
      List.replicate 5 (0 : M) := by decide
  unfold den9
  rw [mul_pow,ht]
  have hf : enc shifts ^9 = (enc shifts ^3)^3 := by ring
  rw [hf,enc_cube,enc_cube,hq]
  have hE : enc (List.replicate 5 (0 : M)) = (5:A) := by
    norm_num [enc, ← AddMonoidAlgebra.one_def]
  rw [hE]
  linear_combination (3:A) * char_three_A

theorem den9K_ninth : den9K^9=1 := by
  rw [den9K,← map_pow,den9_ninth,map_one]

#print axioms num_den9K_coeff
#print axioms den9K_ninth

end APEX.PXP.ThreeNilpotentCertificate
