import Mathlib

/-!
# Universal modular periodicity of Hurwitz quotients

Research implementation. Kernel admission requires a successful pinned Lean
build and axiom audit; this file is not an accepted-theorem registry entry.

The product is defined by the Leibniz recursion and proved equal to the
binomial convolution. No factorial division in finite characteristic.
-/

namespace APEX.PXP.HurwitzPeriodicity

open Finset
open scoped BigOperators

abbrev Seq (R : Type) := ℕ → R

section Algebra
variable {R : Type} [CommRing R]

def shift (a : Seq R) : Seq R := fun n => a (n+1)

def coefficient : ℕ → Seq R → Seq R → R
  | 0, a, b => a 0 * b 0
  | n+1, a, b => coefficient n (shift a) b + coefficient n a (shift b)

def hmul (a b : Seq R) : Seq R := fun n => coefficient n a b
def hunit : Seq R := fun n => if n = 0 then 1 else 0

@[simp] theorem hmul_at_zero (a b : Seq R) :
    hmul a b 0 = a 0 * b 0 := rfl

theorem shift_hmul (a b : Seq R) :
    shift (hmul a b) = hmul (shift a) b + hmul a (shift b) := rfl

@[simp] theorem shift_add (a b : Seq R) : shift (a+b) = shift a + shift b := rfl
@[simp] theorem shift_zero : shift (0 : Seq R) = 0 := rfl
@[simp] theorem shift_smul (r : R) (a : Seq R) : shift (r • a) = r • shift a := rfl

@[simp] theorem shift_hunit : shift (hunit : Seq R) = 0 := by
  funext n
  simp [shift, hunit]

theorem hmul_comm (a b : Seq R) : hmul a b = hmul b a := by
  funext n
  induction n generalizing a b with
  | zero => simp [mul_comm]
  | succ n ih =>
    change hmul (shift a) b n + hmul a (shift b) n =
      hmul (shift b) a n + hmul b (shift a) n
    rw [ih (shift a) b, ih a (shift b)]
    exact add_comm _ _

@[simp] theorem hmul_zero_left (b : Seq R) : hmul 0 b = 0 := by
  funext n
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    change hmul (shift 0) b n + hmul 0 (shift b) n = 0
    rw [shift_zero, ih, ih]
    simp

@[simp] theorem hmul_zero_right (a : Seq R) : hmul a 0 = 0 := by
  rw [hmul_comm, hmul_zero_left]

theorem hmul_add_left (a b c : Seq R) :
    hmul (a+b) c = hmul a c + hmul b c := by
  funext n
  induction n generalizing a b c with
  | zero => simp [add_mul]
  | succ n ih =>
    change hmul (shift (a+b)) c n + hmul (a+b) (shift c) n =
      (hmul (shift a) c n + hmul a (shift c) n) +
      (hmul (shift b) c n + hmul b (shift c) n)
    rw [shift_add, ih, ih]
    simp only [Pi.add_apply]
    ring

theorem hmul_add_right (a b c : Seq R) :
    hmul a (b+c) = hmul a b + hmul a c := by
  rw [hmul_comm a (b+c), hmul_add_left, hmul_comm b a, hmul_comm c a]

theorem hmul_smul_left (r : R) (a b : Seq R) :
    hmul (r • a) b = r • hmul a b := by
  funext n
  induction n generalizing a b with
  | zero => simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  | succ n ih =>
    change hmul (shift (r • a)) b n + hmul (r • a) (shift b) n =
      r * (hmul (shift a) b n + hmul a (shift b) n)
    rw [shift_smul, ih, ih]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem hmul_smul_right (r : R) (a b : Seq R) :
    hmul a (r • b) = r • hmul a b := by
  rw [hmul_comm a (r • b), hmul_smul_left, hmul_comm b a]

@[simp] theorem hunit_hmul (a : Seq R) : hmul hunit a = a := by
  funext n
  induction n generalizing a with
  | zero => simp [hunit]
  | succ n ih =>
    change hmul (shift hunit) a n + hmul hunit (shift a) n = a (n+1)
    rw [shift_hunit, hmul_zero_left, ih]
    simp [shift]

@[simp] theorem hmul_hunit (a : Seq R) : hmul a hunit = a := by
  rw [hmul_comm, hunit_hmul]

theorem hmul_assoc (a b c : Seq R) :
    hmul (hmul a b) c = hmul a (hmul b c) := by
  funext n
  induction n generalizing a b c with
  | zero => simp [mul_assoc]
  | succ n ih =>
    change shift (hmul (hmul a b) c) n = shift (hmul a (hmul b c)) n
    simp only [shift_hmul, hmul_add_left, hmul_add_right, Pi.add_apply]
    rw [ih (shift a) b c, ih a (shift b) c, ih a b (shift c)]
    ring

theorem hmul_finset_sum_left {ι : Type} (s : Finset ι) (a : ι → Seq R) (b : Seq R) :
    hmul (∑ i ∈ s, a i) b = ∑ i ∈ s, hmul (a i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, hmul_add_left, ih]

theorem hmul_finset_sum_right {ι : Type} (s : Finset ι) (a : Seq R) (b : ι → Seq R) :
    hmul a (∑ i ∈ s, b i) = ∑ i ∈ s, hmul a (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, hmul_add_right, ih]

/-- The recursive product really is the standard Hurwitz product. -/
theorem hmul_choose (a b : Seq R) (n : ℕ) :
    hmul a b n = ∑ k ∈ range (n+1), (n.choose k : R) * a k * b (n-k) := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    change hmul (shift a) b n + hmul a (shift b) n =
      ∑ k ∈ range (n+1+1), ((n+1).choose k : R) * a k * b (n+1-k)
    rw [ih, ih]
    let l (k : ℕ) := (n.choose k : R) * a (k+1) * b (n-k)
    let r (k : ℕ) := (n.choose k : R) * a k * b (n-k+1)
    let c (k : ℕ) := ((n+1).choose k : R) * a k * b (n+1-k)
    change (∑ k ∈ range (n+1), l k) + (∑ k ∈ range (n+1), r k) =
      ∑ k ∈ range (n+1+1), c k
    have hz : r (n+1) = 0 := by
      simp [r, Nat.choose_eq_zero_of_lt (show n < n+1 by omega)]
    have hr : (∑ k ∈ range (n+1), r k) =
        r 0 + ∑ k ∈ range (n+1), r (k+1) := by
      calc
        _ = r 0 + ∑ k ∈ range n, r (k+1) := (Finset.sum_range_succ' r n).trans (add_comm _ _)
        _ = _ := by
          rw [Finset.sum_range_succ (fun k => r (k+1)) n, hz, add_zero]
    have h0 : r 0 = c 0 := by simp [r, c]
    have hstep : ∀ k ∈ range (n+1), l k + r (k+1) = c (k+1) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      by_cases he : k = n
      · subst k
        simp [l, r, c, Nat.choose_eq_zero_of_lt (show n < n+1 by omega)]
      · have hb : n-(k+1)+1 = n-k := by omega
        have hc : n+1-(k+1) = n-k := by omega
        simp only [l, r, c, Nat.choose_succ_succ, Nat.cast_add, hb, hc]
        ring
    calc
      _ = r 0 + ∑ k ∈ range (n+1), (l k + r (k+1)) := by
        rw [hr, Finset.sum_add_distrib]
        ring
      _ = c 0 + ∑ k ∈ range (n+1), c (k+1) := by
        rw [h0, Finset.sum_congr rfl hstep]
      _ = _ := (add_comm _ _).trans (Finset.sum_range_succ' c (n+1)).symm

def hpow (a : Seq R) : ℕ → Seq R
  | 0 => hunit
  | n+1 => hmul (hpow a n) a

theorem hpow_at_zero (a : Seq R) (h : a 0 = 1) (n : ℕ) :
    hpow a n 0 = 1 := by
  induction n with
  | zero => simp [hpow, hunit]
  | succ n ih => simp [hpow, h, ih]

/-- Leibniz power rule, proved without an assumed derivation or ring instance. -/
theorem shift_hpow (a : Seq R) (n : ℕ) :
    shift (hpow a (n+1)) = ((n+1 : ℕ) : R) • hmul (hpow a n) (shift a) := by
  induction n with
  | zero => simp [hpow]
  | succ n ih =>
    change shift (hmul (hpow a (n+1)) a) =
      ((n+1+1 : ℕ) : R) • hmul (hpow a (n+1)) (shift a)
    rw [shift_hmul, ih, hmul_smul_left]
    have he : hmul (hmul (hpow a n) (shift a)) a =
        hmul (hpow a (n+1)) (shift a) := by
      change hmul (hmul (hpow a n) (shift a)) a =
        hmul (hmul (hpow a n) a) (shift a)
      rw [hmul_assoc, hmul_assoc, hmul_comm (shift a) a]
    rw [he]
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_succ]
    ring

/-- Coefficientwise reduction commutes with the genuine Hurwitz product. -/
theorem map_hmul {S : Type} [CommRing S] (f : R →+* S) (a b : Seq R) (n : ℕ) :
    f (hmul a b n) = hmul (f ∘ a) (f ∘ b) n := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    change f (hmul (shift a) b n + hmul a (shift b) n) =
      hmul (shift (f ∘ a)) (f ∘ b) n + hmul (f ∘ a) (shift (f ∘ b)) n
    rw [map_add, ih, ih] <;> rfl

end Algebra

section Systems
variable {R : Type} [CommRing R]

/-- A finite family of sequences closed under a fixed linear shift. -/
structure Model (R : Type) [CommRing R] (ι : Type) [Fintype ι] where
  seq : ι → Seq R
  step : ι → ι → R
  law : ∀ i n, seq i (n+1) = ∑ j, step i j * seq j n

def Recognizable (a : Seq R) : Prop :=
  ∃ (ι : Type) (h : Fintype ι) (A : @Model R _ ι h) (i : ι), A.seq i = a

def EventuallyPeriodic (a : Seq R) : Prop :=
  ∃ N T : ℕ, 0 < T ∧ ∀ n, N ≤ n → a (n+T) = a n

def HasRecurrence (a : Seq R) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ c : Fin d → R,
    ∀ n, a (n+d) = ∑ j, c j * a (n+j.val)

theorem model_shift {ι : Type} [Fintype ι] (A : Model R ι) (i : ι) :
    shift (A.seq i) = ∑ j, A.step i j • A.seq j := by
  funext n
  simpa [shift, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using A.law i n

/-- Tensor realization of the product, with the Kronecker-sum transition. -/
noncomputable def tensorModel {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Model R ι) (B : Model R κ) : Model R (ι × κ) := by
  classical
  refine {
    seq := fun i => hmul (A.seq i.1) (B.seq i.2)
    step := fun i j =>
      (if j.2 = i.2 then A.step i.1 j.1 else 0) +
      (if j.1 = i.1 then B.step i.2 j.2 else 0)
    law := ?_ }
  intro i n
  change shift (hmul (A.seq i.1) (B.seq i.2)) n = _
  rw [shift_hmul, model_shift A, model_shift B,
    hmul_finset_sum_left, hmul_finset_sum_right]
  simp only [hmul_smul_left, hmul_smul_right, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Fintype.sum_prod_type, ite_mul, zero_mul]
  congr 1
  · simp
  · rw [Finset.sum_comm]
    simp

theorem recognizable_mul {a b : Seq R} (ha : Recognizable a) (hb : Recognizable b) :
    Recognizable (hmul a b) := by
  obtain ⟨ι, hi, A, i, rfl⟩ := ha
  obtain ⟨κ, hk, B, j, rfl⟩ := hb
  letI : Fintype ι := hi
  letI : Fintype κ := hk
  exact ⟨ι × κ, inferInstance, tensorModel A B, (i,j), rfl⟩

theorem recognizable_unit : Recognizable (hunit : Seq R) := by
  refine ⟨Unit, inferInstance, {
    seq := fun _ => hunit
    step := fun _ _ => 0
    law := ?_ }, (), rfl⟩
  intro i n
  simp [hunit]

theorem recognizable_pow {a : Seq R} (ha : Recognizable a) (n : ℕ) :
    Recognizable (hpow a n) := by
  induction n with
  | zero => exact recognizable_unit
  | succ n ih => exact recognizable_mul ih ha

/-- Every monic constant-coefficient recurrence is a finite linear system. -/
theorem recognizable_of_recurrence {a : Seq R} (h : HasRecurrence a) :
    Recognizable a := by
  classical
  obtain ⟨d, hd, c, hc⟩ := h
  refine ⟨Fin d, inferInstance, {
    seq := fun i n => a (n+i.val)
    step := fun i j =>
      if h : i.val+1 < d then
        if j = (⟨i.val+1,h⟩ : Fin d) then 1 else 0
      else c j
    law := ?_ }, ⟨0,hd⟩, ?_⟩
  · intro i n
    by_cases h : i.val+1 < d
    · simp [h, ite_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · have he : i.val+1 = d := by have := i.isLt; omega
      simp only [dif_neg h]
      rw [show n+1+i.val = n+d by omega]
      exact hc n
  · funext n
    simp

/-- Finite deterministic state space implies eventual periodicity. -/
theorem eventuallyPeriodic_of_recognizable [Finite R] {a : Seq R}
    (h : Recognizable a) : EventuallyPeriodic a := by
  classical
  obtain ⟨ι, hf, A, i, rfl⟩ := h
  letI : Fintype ι := hf
  let x : ℕ → ι → R := fun n j => A.seq j n
  let step : (ι → R) → (ι → R) := fun v j => ∑ k, A.step j k * v k
  have hx (n : ℕ) : x (n+1) = step (x n) := by
    funext j
    exact A.law j n
  obtain ⟨p,q,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite x
  have ordered (p q : ℕ) (hlt : p < q) (he : x p = x q) :
      EventuallyPeriodic (A.seq i) := by
    have same (k : ℕ) : x (p+k) = x (q+k) := by
      induction k with
      | zero => simpa using he
      | succ k ih =>
        calc
          x (p+(k+1)) = step (x (p+k)) := hx (p+k)
          _ = step (x (q+k)) := congrArg step ih
          _ = x (q+(k+1)) := (hx (q+k)).symm
    refine ⟨p, q-p, by omega, ?_⟩
    intro n hn
    have hh : x n = x (n+(q-p)) := by
      calc
        x n = x (p+(n-p)) := congrArg x (by omega)
        _ = x (q+(n-p)) := same _
        _ = x (n+(q-p)) := congrArg x (by omega)
    exact (congrFun hh i).symm
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ordered p q hlt heq
  · exact ordered q p hlt heq.symm

end Systems

section Modular

/-- A normalized Hurwitz series has exponent dividing the modulus.
This proof works unchanged for every positive modulus. -/
theorem hpow_modulus (m : ℕ) (hm : 0 < m) (u : Seq (ZMod m))
    (hu : u 0 = 1) : hpow u m = hunit := by
  cases m with
  | zero => omega
  | succ m =>
    have hz : ((m+1 : ℕ) : ZMod (m+1)) = 0 := by simp
    have hs : shift (hpow u (m+1)) = 0 := by
      rw [shift_hpow, hz, zero_smul]
    funext n
    cases n with
    | zero => simpa [hunit] using hpow_at_zero u hu (m+1)
    | succ n =>
      have he := congrFun hs n
      simpa [shift, hunit] using he

/-- Universal theorem over Z/m: every quotient of monic recurrent Hurwitz
series with normalized denominator is eventually periodic. -/
theorem universal_hurwitz_periodicity (m : ℕ) (hm : 0 < m)
    (u v q : Seq (ZMod m)) (hu : u 0 = 1)
    (hU : HasRecurrence u) (hV : HasRecurrence v)
    (hq : hmul u q = v) : EventuallyPeriodic q := by
  cases m with
  | zero => omega
  | succ m =>
    letI : NeZero (m+1) := ⟨by omega⟩
    have he : q = hmul (hpow u m) v := by
      calc
        q = hmul hunit q := (hunit_hmul q).symm
        _ = hmul (hpow u (m+1)) q := by rw [hpow_modulus _ hm u hu]
        _ = hmul (hpow u m) v := by
          change hmul (hmul (hpow u m) u) q = _
          rw [hmul_assoc, hq]
    rw [he]
    exact eventuallyPeriodic_of_recognizable
      (recognizable_mul (recognizable_pow (recognizable_of_recurrence hU) m)
        (recognizable_of_recurrence hV))

/-- The quotient exists explicitly modulo every positive integer. -/
theorem modular_quotient_exists (m : ℕ) (hm : 0 < m) (u v : Seq (ZMod m))
    (hu : u 0 = 1) : ∃ q, hmul u q = v := by
  cases m with
  | zero => omega
  | succ m =>
    refine ⟨hmul (hpow u m) v, ?_⟩
    rw [← hmul_assoc, hmul_comm u (hpow u m)]
    change hmul (hpow u (m+1)) v = v
    rw [hpow_modulus _ hm u hu, hunit_hmul]

/-- Monic recurrences descend along coefficient reduction. -/
theorem recurrence_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) {a : Seq R} (h : HasRecurrence a) :
    HasRecurrence (f ∘ a) := by
  obtain ⟨d,hd,c,hc⟩ := h
  refine ⟨d,hd,fun j => f (c j),?_⟩
  intro n
  change f (a (n+d)) = ∑ j, f (c j) * f (a (n+j.val))
  rw [hc, map_sum]
  simp only [map_mul]

/-- Integer formulation: the conclusion applies to the actual binomial
quotient, not just a finite-state approximation of its coefficients. -/
theorem integer_hurwitz_quotient_periodic (m : ℕ) (hm : 0 < m)
    (u v q : Seq ℤ) (hu : u 0 = 1)
    (hU : HasRecurrence u) (hV : HasRecurrence v)
    (hq : ∀ n, (∑ k ∈ range (n+1), (n.choose k : ℤ) * u k * q (n-k)) = v n) :
    EventuallyPeriodic (fun n => (q n : ZMod m)) := by
  let f : ℤ →+* ZMod m := Int.castRingHom (ZMod m)
  have he : hmul (f ∘ u) (f ∘ q) = f ∘ v := by
    funext n
    rw [← map_hmul f u q n, hmul_choose, hq] <;> rfl
  exact universal_hurwitz_periodicity m hm (f ∘ u) (f ∘ v) (f ∘ q)
    (by change f (u 0) = 1; rw [hu, map_one])
    (recurrence_map f hU) (recurrence_map f hV) he

end Modular

#print axioms hmul_choose
#print axioms shift_hpow
#print axioms hpow_modulus
#print axioms tensorModel
#print axioms eventuallyPeriodic_of_recognizable
#print axioms universal_hurwitz_periodicity
#print axioms modular_quotient_exists
#print axioms integer_hurwitz_quotient_periodic

end APEX.PXP.HurwitzPeriodicity
