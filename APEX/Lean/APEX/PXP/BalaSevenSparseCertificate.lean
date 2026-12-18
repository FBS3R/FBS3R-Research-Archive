import APEX.PXP.HurwitzNaturality
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.QuadraticAlgebra.Basic
namespace APEX.PXP.SevenSparseCertificate
open AddMonoidAlgebra APEX.PXP.HurwitzGroupAlgebra
variable {R A : Type*} [CommRing R] [AddCommMonoid A]
noncomputable def enc : List (A × R) → AddMonoidAlgebra R A
  | [] => 0
  | (a,r)::xs => single a r + enc xs
def conv (xs ys : List (A × R)) : List (A × R) :=
  xs.flatMap (fun x => ys.map fun y => (x.1+y.1,x.2*y.2))
theorem enc_append (xs ys : List (A × R)) : enc (xs++ys) = enc xs+enc ys := by
  induction xs with
  | nil => simp [enc]
  | cons x xs ih => obtain ⟨a,r⟩ := x; simp [enc,ih,add_assoc]
theorem enc_map_single (a : A) (r : R) (ys : List (A × R)) :
    enc (ys.map fun y => (a+y.1,r*y.2)) = single a r*enc ys := by
  induction ys with
  | nil => simp [enc]
  | cons y ys ih => obtain ⟨b,t⟩ := y; simp [enc,ih,mul_add,single_mul_single]
theorem enc_conv (xs ys : List (A × R)) : enc (conv xs ys) = enc xs*enc ys := by
  induction xs with
  | nil => simp [enc,conv]
  | cons x xs ih =>
    obtain ⟨a,r⟩ := x
    simp [enc,conv,enc_append,enc_map_single,add_mul,← ih]
theorem pair_enc (w : A → R) (xs : List (A × R)) :
    pairModes w (enc xs) = (xs.map fun (a,r) => r*w a).sum := by
  induction xs with
  | nil => simp [enc]
  | cons x xs ih =>
    obtain ⟨a,r⟩ := x
    simp [enc,ih,pairModes_single]
#print axioms enc_conv
#print axioms pair_enc

theorem enc_frob {p : ℕ} [Fact p.Prime] [CharP R p] [Nontrivial R]
    (xs : List (A × R)) :
    enc xs ^ p = enc (xs.map fun (a,r) => (p • a,r^p)) := by
  let M := AddMonoidAlgebra R A
  let _ : CharP M p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
      rw [AddMonoidAlgebra.natCast_def,CharP.cast_eq_zero,single_zero])
  induction xs with
  | nil => simp [enc,zero_pow (Fact.out : p.Prime).ne_zero]
  | cons x xs ih =>
    obtain ⟨a,r⟩ := x
    simp only [enc,List.map_cons,add_pow_char, single_pow,ih]

theorem enc_zmod7_exp48 {A : Type*} [AddCommMonoid A]
    (d6 : List (A × ZMod 7)) (D : AddMonoidAlgebra (ZMod 7) A)
    (h6 : D^6 = enc d6) :
    D^48 = enc (conv d6 (d6.map fun (a,r) => (7 • a,r))) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have H (r : ZMod 7) : r^7 = r := by
    exact (by decide : ∀ x : ZMod 7, x^7=x) r
  have ht : (d6.map (fun (a,r) => (7 • a,r^7))) =
      d6.map (fun (a,r) => (7 • a,r)) := by
    apply List.map_congr_left
    rintro ⟨a,r⟩ _
    change (7 • a,r^7) = (7 • a,r)
    rw [H]
  rw [show (48:ℕ)=6+6*7 by decide,pow_add,pow_mul,h6,enc_frob,ht,enc_conv]

def addMode [DecidableEq A] (a : A) (r : R) : List (A × R) → List (A × R)
  | [] => [(a,r)]
  | (b,t)::ys => if a=b then (b,r+t)::ys else (b,t)::addMode a r ys
theorem enc_addMode [DecidableEq A] (a : A) (r : R) (xs : List (A × R)) :
    enc (addMode a r xs) = single a r + enc xs := by
  induction xs with
  | nil => simp [enc,addMode]
  | cons x xs ih =>
    obtain ⟨b,t⟩ := x
    by_cases h : a=b
    · subst b
      simp [addMode,enc,single_add,add_assoc]
    · simp [addMode,enc,h,ih]
      ac_rfl
def reduceModes [DecidableEq A] : List (A × R) → List (A × R)
  | [] => []
  | (a,r)::ys => addMode a r (reduceModes ys)
theorem enc_reduceModes [DecidableEq A] (xs : List (A × R)) :
    enc (reduceModes xs) = enc xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => obtain ⟨a,r⟩ := x; simp [reduceModes,enc,enc_addMode,ih]
def sparsePow [DecidableEq A] (xs : List (A × R)) : ℕ → List (A × R)
  | 0 => [(0,1)]
  | k+1 => reduceModes (conv (sparsePow xs k) xs)
theorem enc_sparsePow [DecidableEq A] (xs : List (A × R)) (k : ℕ) :
    enc (sparsePow xs k) = enc xs ^ k := by
  induction k with
  | zero => simp [sparsePow,enc,AddMonoidAlgebra.one_def]
  | succ k ih => simp [sparsePow,enc_reduceModes,enc_conv,ih,pow_succ]
#print axioms enc_frob
#print axioms enc_zmod7_exp48
#print axioms enc_reduceModes
#print axioms enc_sparsePow
abbrev M49 := ZMod 49 × ZMod 49
abbrev G7 := QuadraticAlgebra (ZMod 7) (-1) 0
def d7 : List (M49 × ZMod 7) := [((0,0),4),((1,1),1),((-1,-1),1),((-1,1),1),((1,-1),1)]
def f7 : List (M49 × G7) := [((1,0),2),((-1,0),-2),
  ((0,1),⟨0,2⟩),((0,-1),⟨0,-2⟩)]
def d6Sch : List (M49 × ZMod 7) := sparsePow d7 6
def d6Residue (t : M49 × ZMod 7) : Bool :=
  t.2 != 0 && ((t.1.1.val%7=1 || t.1.1.val%7=6) && t.1.2.val%7=0 ||
               (t.1.2.val%7=1 || t.1.2.val%7=6) && t.1.1.val%7=0)
def onNil (a : M49) : Bool := a.1.val%7=0 && a.2.val%7=0
def usefulD6 := d6Sch.filter d6Residue
def toG (t : M49 × ZMod 7) : M49 × G7 := (t.1, ⟨t.2,0⟩)
def mixedCalc : List (M49 × G7) :=
  reduceModes ((conv f7
    ((conv usefulD6 (d6Sch.map fun (a,r) => (7 • a,r))).map toG)).filter (fun t => onNil t.1))
def evalMix (k : ℕ) (xs : List (M49 × G7)) : G7 :=
  (xs.map fun (a,r) => r * (⟨(a.1.val/7 : ℕ),(a.2.val/7 : ℕ)⟩ : G7)^k).sum
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem evaluated_mix :
  ((List.range 12).map fun j => evalMix (4*j+3) mixedCalc) =
    ([6,6,1,1,4,6,5,3,3,2,1,4] : List G7) := by decide
#print axioms evaluated_mix
end APEX.PXP.SevenSparseCertificate
