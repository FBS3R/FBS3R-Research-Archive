import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace APEX.PXP.FiniteSpectralPeriod

/-- All powers of any given element of a finite monoid repeat after at most its
cardinality, with individual period at most its cardinality. -/
theorem power_small_period {R : Type*} [Monoid R] [Fintype R] (x : R) :
    ∃ d : ℕ, 0 < d ∧ d ≤ Fintype.card R ∧
      ∀ n : ℕ, Fintype.card R ≤ n → x^(n+d) = x^n := by
  let k := Fintype.card R
  let f : Fin (k+1) → R := fun i => x^i.val
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [k])
  have hg (u v : Fin (k+1)) (h : u.val < v.val) (hv : f u = f v) :
      ∃ d : ℕ, 0 < d ∧ d ≤ k ∧ ∀ n : ℕ, k ≤ n → x^(n+d) = x^n := by
    refine ⟨v.val-u.val, by omega, by omega, ?_⟩
    intro n hn
    have hu : u.val ≤ n := by omega
    have hm : x^(n + (v.val-u.val)) = x^v.val * x^(n-u.val) := by
      rw [← pow_add]; congr 1; omega
    have h₀ : x^u.val = x^v.val := hv
    rw [hm, ← h₀, ← pow_add]
    congr 1
    omega
  rcases lt_or_gt_of_ne hij with h | h
  · exact hg i j h he
  · exact hg j i h he.symm

/-- One uniform period for every possible frequency in a finite monoid. -/
theorem power_factorial_period {R : Type*} [Monoid R] [Fintype R] (x : R)
    {n : ℕ} (hn : Fintype.card R ≤ n) :
    x^(n+(Fintype.card R).factorial) = x^n := by
  obtain ⟨d,hd,hdk,h⟩ := power_small_period x
  obtain ⟨l,hl⟩ := Nat.dvd_factorial hd hdk
  rw [hl]
  clear hl
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h (n+d*l) (by omega), ih]

/-- Every finite exponential sum over a finite semiring repeats after an explicit
uniform threshold, with the same bound independent of number of summands. -/
theorem exponential_sum_period {R ι : Type*} [Semiring R] [Fintype R] [Fintype ι]
    (weight base : ι → R) {n : ℕ} (hn : Fintype.card R ≤ n) :
    (∑ i, weight i * base i ^ (n + (Fintype.card R).factorial)) =
      (∑ i, weight i * base i ^ n) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [power_factorial_period _ hn]

/-- A known tail period makes testing another shift reducible to one complete
tail block. No arithmetic structure on the sequence values is needed. -/
theorem test_shift_on_block {R : Type*} (a : ℕ → R) (N P d : ℕ) (hP : 0 < P)
    (period : ∀ n, N ≤ n → a (n+P) = a n) :
    (∀ n, N ≤ n → a (n+d) = a n) ↔
      (∀ j, j < P → a (N+j+d) = a (N+j)) := by
  constructor
  · intro h j _
    exact h (N+j) (by omega)
  · intro h
    have shift (n : ℕ) (hn : N ≤ n) (k : ℕ) : a (n+P*k) = a n := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, period _ (by omega), ih]
    intro n hn
    let j := (n-N)%P
    let k := (n-N)/P
    have hj : j < P := Nat.mod_lt _ hP
    have he : n = N+j+P*k := by
      have hh := Nat.mod_add_div (n-N) P
      dsimp [j,k]
      omega
    have h₀ : a n = a (N+j) := by rw [he, shift _ (by omega)]
    have hd : n+d = (N+j+d)+P*k := by omega
    rw [hd, shift _ (by omega), h₀]
    exact h j hj

/-- The least positive tail period divides every tail period, at the same
fixed tail origin. -/
theorem least_period_dvd {R : Type*} (a : ℕ → R) (N d T : ℕ) (hd : 0 < d)
    (period : ∀ n, N ≤ n → a (n+d) = a n)
    (minimal : ∀ q, 0 < q → (∀ n, N ≤ n → a (n+q) = a n) → d ≤ q)
    (other : ∀ n, N ≤ n → a (n+T) = a n) : d ∣ T := by
  refine Nat.dvd_of_mod_eq_zero ?_
  by_contra hn
  have shift (n : ℕ) (hN : N ≤ n) (k : ℕ) : a (n+d*k) = a n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, period _ (by omega), ih]
  have hx : ∀ n, N ≤ n → a (n+T%d) = a n := by
    intro n hN
    calc
      a (n+T%d) = a (n+T%d+d*(T/d)) := (shift _ (by omega) _).symm
      _ = a (n+T) := by rw [Nat.add_assoc, Nat.mod_add_div]
      _ = a n := other n hN
  exact (not_le_of_gt (Nat.mod_lt T hd)) (minimal _ (Nat.pos_of_ne_zero hn) hx)

#print axioms least_period_dvd
#print axioms power_factorial_period
#print axioms exponential_sum_period
#print axioms test_shift_on_block
end APEX.PXP.FiniteSpectralPeriod
