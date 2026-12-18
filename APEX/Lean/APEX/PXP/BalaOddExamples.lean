import APEX.PXP.BalaOddWindow

namespace APEX.PXP.BalaExactPeriod
open Finset ExactPeriod

def fastChoose (n k : ℕ) : ℕ := n.factorial / (k.factorial * (n-k).factorial)

theorem fastChoose_eq {n k : ℕ} (h : k ≤ n) : fastChoose n k = n.choose k := by
  unfold fastChoose
  rw [← Nat.choose_mul_factorial_mul_factorial h, Nat.mul_assoc]
  exact Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))

def sumLoop {R : Type*} [AddMonoid R] (f : ℕ → R) : ℕ → R
  | 0 => 0
  | n+1 => sumLoop f n + f n

theorem sumLoop_eq {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    sumLoop f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [sumLoop]
  | succ n ih => rw [sumLoop, sum_range_succ, ih]

def oddTable (m : ℕ) : ℕ → List ℤ
  | 0 => []
  | n+1 =>
    let t := oddTable m n
    t ++ [(((m/2+1 : ℕ) : ℤ) * (2 - sumLoop (fun k =>
      (fastChoose (4*n+3) (4*k+3) : ℤ) * (-4)^(n-k) * (t[k]?.getD 0)) n)) % m]

@[simp] theorem oddTable_length (m n : ℕ) : (oddTable m n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [oddTable, ih]

theorem half_inverse (m : ℕ) (hm : m%2=1) (hc : Nat.Coprime 2 m) :
    ((m/2+1 : ℕ) : ZMod m) = (2 : ZMod m)⁻¹ := by
  have E : 2*(m/2+1) = m+1 := by omega
  have C : (2 : ZMod m)*((m/2+1 : ℕ) : ZMod m) = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      ZMod.natCast_self, zero_add] using congrArg (fun n : ℕ => (n : ZMod m)) E
  have hi : (2 : ZMod m)*(2 : ZMod m)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one 2 hc
  linear_combination (2 : ZMod m)⁻¹*C - ((m/2+1 : ℕ) : ZMod m)*hi

theorem oddTable_correct (m n j : ℕ) (hm : m%2=1) (hc : Nat.Coprime 2 m) (hj : j < n) :
    (((oddTable m n)[j]?.getD 0 : ℤ) : ZMod m) = oddResidue m j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [oddTable]
    by_cases h : j < n
    · rw [List.getElem?_append_left (by simpa using h)]
      exact ih j h
    · have he : j = n := by omega
      subst j
      rw [List.getElem?_append_right (by simp), oddTable_length, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some, ZMod.intCast_mod]
      rw [oddResidue, sumLoop_eq, ← Fin.sum_univ_eq_sum_range]
      rw [Int.cast_mul, Int.cast_natCast, half_inverse m hm hc]
      push_cast
      congr 2
      apply sum_congr rfl
      intro k _
      rw [ih k.val k.isLt, fastChoose_eq (by have := k.isLt; omega)]

theorem window_from_table (m S d B : ℕ) (hm : m%2=1) (hc : Nat.Coprime 2 m)
    (hB : S+m^2+d ≤ B)
    (h : ∀ j : Fin (m^2), (oddTable m B)[S+j.val+d]? = (oddTable m B)[S+j.val]?) :
    ∀ j < m^2, oddResidue m (S+j+d) = oddResidue m (S+j) := by
  intro j hj
  have H := congrArg (fun o : Option ℤ => ((o.getD 0 : ℤ) : ZMod m)) (h ⟨j,hj⟩)
  rw [oddTable_correct m B _ hm hc (by omega), oddTable_correct m B _ hm hc (by omega)] at H
  exact H

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem odd_three_period : Tail (oddResidue 3) 0 2 := by
  apply (odd_prime_power_window 3 1 (by decide) (by decide) 0 2).mpr
  exact window_from_table 3 0 2 11 (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem odd_five_period : Tail (oddResidue 5) 0 1 := by
  apply (odd_prime_power_window 5 1 (by decide) (by decide) 0 1).mpr
  exact window_from_table 5 0 1 26 (by decide) (by decide) (by decide) (by decide)

theorem odd_three_exact (S d : ℕ) (hd : 0 < d) :
    Tail (oddResidue 3) S d ↔ 2 ∣ d := by
  constructor
  · intro h
    have H := tail_transfer odd_three_period (by decide : 0 < 2) h
    have H' := tail_remainder H odd_three_period
    by_contra hn
    have he : d % 2 = 1 := by omega
    rw [he] at H'
    have HK := H' 0 le_rfl
    have H₀ := oddTable_correct 3 2 0 (by decide) (by decide) (by decide)
    have H₁ := oddTable_correct 3 2 1 (by decide) (by decide) (by decide)
    change oddResidue 3 1 = oddResidue 3 0 at HK
    rw [← H₀, ← H₁] at HK
    have Hx : (oddTable 3 2)[0]? = some 1 := by decide
    have Hy : (oddTable 3 2)[1]? = some 2 := by decide
    rw [Hx,Hy] at HK
    exact (by decide : (2 : ZMod 3) ≠ 1) HK
  · rintro ⟨k,rfl⟩
    exact tail_mono (tail_mul odd_three_period k) (Nat.zero_le S)

theorem odd_five_exact (S d : ℕ) : Tail (oddResidue 5) S d :=
  tail_mono (by simpa using tail_mul odd_five_period d) (Nat.zero_le S)

#print axioms oddTable_correct
#print axioms odd_three_exact
#print axioms odd_five_exact

theorem oddTable_range (m n j : ℕ) (hm : 0 < m) (hj : j < n) :
    0 ≤ (oddTable m n)[j]?.getD 0 ∧ (oddTable m n)[j]?.getD 0 < m := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [oddTable]
    by_cases h : j < n
    · rw [List.getElem?_append_left (by simpa using h)]
      exact ih j h
    · have he : j = n := by omega
      subst j
      rw [List.getElem?_append_right (by simp), oddTable_length, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

theorem exact_pure_table (m T : ℕ) (hm : m%2=1) (hc : Nat.Coprime 2 m)
    (hT : Tail (oddResidue m) 0 T) (ht : 0 < T)
    (h : ∀ d : Fin T, 0 < d.val → ∃ j : Fin T,
      (oddTable m (2*T))[j.val+d.val]?.getD 0 ≠ (oddTable m (2*T))[j.val]?.getD 0)
    (S d : ℕ) :
    Tail (oddResidue m) S d ↔ T ∣ d := by
  constructor
  · intro H
    by_cases hd : d=0
    · simp [hd]
    · have H' := tail_transfer hT ht H
      have R := tail_remainder H' hT
      apply Nat.dvd_of_mod_eq_zero
      by_contra hn
      obtain ⟨j,hj⟩ := h ⟨d%T,Nat.mod_lt _ ht⟩ (Nat.pos_of_ne_zero hn)
      have H₀ := oddTable_correct m (2*T) j.val hm hc (by have := j.isLt; omega)
      have H₁ := oddTable_correct m (2*T) (j.val+d%T) hm hc
        (by have := j.isLt; have := Nat.mod_lt d ht; omega)
      have H₂ := R j.val (Nat.zero_le _)
      rw [← H₁, ← H₀] at H₂
      have E := (ZMod.intCast_eq_intCast_iff _ _ _).mp H₂
      have A := oddTable_range m (2*T) j.val (by omega) (by have := j.isLt; omega)
      have B := oddTable_range m (2*T) (j.val+d%T) (by omega)
        (by have := j.isLt; have := Nat.mod_lt d ht; omega)
      apply hj
      change ((oddTable m (2*T))[j.val+d%T]?.getD 0) = (oddTable m (2*T))[j.val]?.getD 0
      unfold Int.ModEq at E
      rwa [Int.emod_eq_of_lt B.1 B.2, Int.emod_eq_of_lt A.1 A.2] at E
  · rintro ⟨k,rfl⟩
    exact tail_mono (tail_mul hT k) (Nat.zero_le S)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 15000 in
theorem odd_seven_exact (S d : ℕ) : Tail (oddResidue 7) S d ↔ 12 ∣ d := by
  apply exact_pure_table 7 12 (by decide) (by decide) _ (by decide) _ S d
  · apply (odd_prime_power_window 7 1 (by decide) (by decide) 0 12).mpr
    exact window_from_table 7 0 12 61 (by decide) (by decide) (by decide) (by decide)
  · decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 15000 in
theorem odd_nine_exact (S d : ℕ) : Tail (oddResidue 9) S d ↔ 6 ∣ d := by
  apply exact_pure_table 9 6 (by decide) (by decide) _ (by decide) _ S d
  · apply (odd_prime_power_window 3 2 (by decide) (by decide) 0 6).mpr
    exact window_from_table 9 0 6 87 (by decide) (by decide) (by decide) (by decide)
  · decide

#print axioms odd_seven_exact
#print axioms odd_nine_exact
end APEX.PXP.BalaExactPeriod
