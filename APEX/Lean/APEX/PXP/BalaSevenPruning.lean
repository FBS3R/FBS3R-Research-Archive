import APEX.PXP.BalaSevenSparseCertificate
import Mathlib.Tactic.LinearCombination

namespace APEX.PXP.SevenSparseCertificate
open AddMonoidAlgebra APEX.PXP.HurwitzGroupAlgebra
variable {R A : Type*} [CommRing R] [AddCommMonoid A]

def mod7r : ZMod 49 →+* ZMod 7 := ZMod.castHom (by decide : 7 ∣ 49) _
theorem mod7r_val : ∀ a : ZMod 49, (mod7r a).val = a.val%7 := by decide
theorem nil_scalar (a b c : ZMod 49) (h : (a+(b+7 • c)).val%7=0) :
    b.val%7 = (-a).val%7 := by
  have H : mod7r (a+(b+7 • c)) = 0 := by
    apply ZMod.val_injective 7
    simpa only [mod7r_val,ZMod.val_zero] using h
  simp only [map_add,map_nsmul] at H
  rw [nsmul_eq_mul,show (↑(7:ℕ) : ZMod 7)=0 by decide,zero_mul,add_zero] at H
  have E : mod7r b = mod7r (-a) := by rw [map_neg]; linear_combination H
  simpa only [mod7r_val] using congrArg (ZMod.val (n:=7)) E
def leftGood (b : M49) : Bool :=
  ((b.1.val%7=1 || b.1.val%7=6) && b.2.val%7=0 ||
   (b.2.val%7=1 || b.2.val%7=6) && b.1.val%7=0)
theorem left_of_nil (a b c : M49) (ha : a ∈ f7.map Prod.fst)
    (h : onNil (a+(b+7 • c)) = true) : leftGood b = true := by
  have H : (a.1+(b.1+7•c.1)).val%7=0 ∧ (a.2+(b.2+7•c.2)).val%7=0 := by
    simpa [onNil] using h
  obtain ⟨h₁,h₂⟩ := H
  have H₁ := nil_scalar _ _ _ h₁
  have H₂ := nil_scalar _ _ _ h₂
  rw [show (f7.map Prod.fst) = ([(1,0),(-1,0),(0,1),(0,-1)] : List M49) from rfl] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with ha|ha|ha|ha <;> subst a
  all_goals (simp only [leftGood,H₁,H₂]; decide)

theorem sum_filter_of_zero {S C : Type*} [AddMonoid C] (f : S → Bool) (g : S → C)
    (xs : List S) (h : ∀ a ∈ xs, f a = false → g a = 0) :
    ((xs.filter f).map g).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have H := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases he : f a
    · have hga := h a (by simp) he
      simp [he,H,hga]
    · simp [he,H]

theorem sum_conv {C : Type*} [AddMonoid C] (g : A × R → C) (xs ys : List (A × R)) :
    ((conv xs ys).map g).sum =
      (xs.map fun x => (ys.map fun y => g (x.1+y.1,x.2*y.2)).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [conv,List.map_append,List.map_map,Function.comp_def,← ih]

theorem nil_keep_addMode {R A : Type*} [CommRing R] [AddCommMonoid A] [DecidableEq A]
    (good : A → Bool) (a : A) (r : R) (xs : List (A × R))
    (ha : good a = true) (h : ∀ x ∈ xs, good x.1 = true) :
    ∀ x ∈ addMode a r xs, good x.1 = true := by
  induction xs with
  | nil => simpa [addMode] using ha
  | cons b xs ih =>
    obtain ⟨b,t⟩ := b
    have H : good b = true := h (b,t) (by simp)
    have H' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases hab : a=b
    · simp only [addMode,hab,ite_true,List.mem_cons]
      rintro x (rfl|hx)
      · exact H
      · exact h x (List.mem_cons_of_mem _ hx)
    · simp only [addMode,hab,ite_false,List.mem_cons]
      rintro x (rfl|hx)
      · exact H
      · exact H' x hx

theorem nil_keep_norm {R A : Type*} [CommRing R] [AddCommMonoid A] [DecidableEq A]
    (good : A → Bool) (xs : List (A × R))
    (h : ∀ x ∈ xs, good x.1 = true) :
    ∀ x ∈ reduceModes xs, good x.1 = true := by
  induction xs with
  | nil => simp [reduceModes]
  | cons a xs ih =>
    obtain ⟨a,r⟩ := a
    exact nil_keep_addMode good a r _ (h (a,r) (List.mem_cons_self)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
def phase7 (k : ℕ) (u : M49) : G7 :=
  (⟨(u.1.val/7 : ℕ),(u.2.val/7 : ℕ)⟩ : G7)^k
def cut7 (k : ℕ) (u : M49) : G7 :=
  if onNil u then phase7 k u else 0
def weightTrip (k : ℕ) (a : M49 × G7) (b c : M49 × ZMod 7) : G7 :=
  (a.2 * (toG (b.1, b.2*c.2)).2) * cut7 k (a.1+(b.1+7•c.1))
theorem weightTrip_zero (k : ℕ) (a : M49 × G7) (b c : M49 × ZMod 7)
    (ha : a ∈ f7) (hb : d6Residue b = false) :
    weightTrip k a b c = 0 := by
  by_cases hz : b.2=0
  · unfold weightTrip
    rw [hz,zero_mul,show (toG (b.1,(0 : ZMod 7))).2 = 0 by rfl,mul_zero,zero_mul]
  · have hn : leftGood b.1 = false := by simpa [d6Residue,leftGood,hz] using hb
    have H : onNil (a.1+(b.1+7•c.1)) = false := by
      cases h : onNil (a.1+(b.1+7•c.1))
      · rfl
      · have := left_of_nil a.1 b.1 c.1 (List.mem_map_of_mem ha) h
        rw [hn] at this
        contradiction
    unfold weightTrip cut7
    rw [H]
    simp

def raw7 (d e : List (M49 × ZMod 7)) : List (M49 × G7) :=
  conv f7 ((conv d (e.map fun (a,r) => (7 • a,r))).map toG)

theorem weight_trip_expand (k : ℕ) (d e : List (M49 × ZMod 7)) :
    ((raw7 d e).map fun t => t.2 * cut7 k t.1).sum =
      (f7.map fun a => (d.map fun b => (e.map (weightTrip k a b)).sum).sum).sum := by
  unfold raw7
  rw [sum_conv]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  simp only [List.map_map,Function.comp_def]
  rw [sum_conv]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  rfl

theorem weight_prune (k : ℕ) (d e : List (M49 × ZMod 7)) :
    ((raw7 (d.filter d6Residue) e).map fun t => t.2 * cut7 k t.1).sum =
      ((raw7 d e).map fun t => t.2 * cut7 k t.1).sum := by
  rw [weight_trip_expand,weight_trip_expand]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  apply sum_filter_of_zero
  intro b _ hb
  have H (c : M49 × ZMod 7) : weightTrip k a b c = 0 := weightTrip_zero k a b c ha hb
  have E : e.map (weightTrip k a b) = e.map (fun _ => 0) := by
    apply List.map_congr_left
    intro x _
    exact H x
  rw [E]
  induction e with
  | nil => rfl
  | cons c e ih => simp
#print axioms weight_prune
theorem evaluated_raw_eq (k : ℕ) :
    evalMix k mixedCalc = pairModes (cut7 k) (enc (raw7 d6Sch d6Sch)) := by
  let src := raw7 usefulD6 d6Sch
  have Hsame : mixedCalc = reduceModes (src.filter fun t => onNil t.1) := rfl
  have hnil (a : M49 × G7) (ha : a ∈ mixedCalc) : onNil a.1 = true := by
    rw [Hsame] at ha
    apply nil_keep_norm onNil _ _ a ha
    intro x hx
    exact (List.mem_filter.mp hx).2
  have hEval : evalMix k mixedCalc = pairModes (cut7 k) (enc mixedCalc) := by
    rw [pair_enc]
    unfold evalMix
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    obtain ⟨a,r⟩ := t
    change r*phase7 k a = r*cut7 k a
    have H := hnil (a,r) ht
    simp [cut7,H]
  rw [hEval,Hsame,enc_reduceModes,pair_enc,pair_enc]
  exact ((sum_filter_of_zero (fun t : M49 × G7 => onNil t.1)
    (fun t => t.2*cut7 k t.1) src (by intro a _ ha; simp [cut7,ha])).trans
    (weight_prune k d6Sch d6Sch))
#print axioms evaluated_raw_eq
#print axioms left_of_nil
#print axioms nil_scalar
end APEX.PXP.SevenSparseCertificate
