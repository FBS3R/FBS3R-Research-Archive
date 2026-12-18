import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace APEX.PXP.SevenMomentClasses
abbrev K := QuadraticAlgebra (ZMod 7) (-1) 0

def pow48Fast (z : K) : K :=
  let c := z*(z*z)
  let a := c*c
  let b := a*a
  let d := b*b
  d*d

theorem pow48Fast_eq (z : K) : pow48Fast z = z^48 := by
  simp only [pow48Fast]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem fermatPairFast :
    ∀ a b : ZMod 7, pow48Fast (⟨a,b⟩ : K) = if a=0 ∧ b=0 then 0 else 1 := by
  decide

theorem fermatPair :
    ∀ a b : ZMod 7, (⟨a,b⟩ : K) ^ 48 = if a=0 ∧ b=0 then 0 else 1 := by
  intro a b
  rw [← pow48Fast_eq, fermatPairFast]

theorem pow48_of_ne_zero (z : K) (h : z ≠ 0) : z^48 = 1 := by
  obtain ⟨a,b⟩ := z
  rw [fermatPair]
  apply ite_eq_right
  rintro ⟨rfl,rfl⟩
  exact h rfl

theorem momentPower_reduces (n : ℕ) (z : K) : z^(4*n+3) = z^(4*(n%12)+3) := by
  by_cases hz : z=0
  · subst z
    rw [zero_pow (by omega : 4*n+3≠0),zero_pow (by omega : 4*(n%12)+3≠0)]
  have he : 4*n+3 = (4*(n%12)+3) + 48*(n/12) := by omega
  rw [he,pow_add,pow_mul,pow48_of_ne_zero z hz,one_pow,mul_one]

/-- The divisibility cut does not alter the twelve-class dependence
of the reduced moments. -/
noncomputable def cutWeight (k : ℕ) (u : ZMod 49 × ZMod 49) : K :=
  if u.1.val%7=0 ∧ u.2.val%7=0
  then (⟨(u.1.val/7 : ℕ), (u.2.val/7 : ℕ)⟩ : K)^k else 0

theorem cutWeight_reduces (n : ℕ) (u : ZMod 49 × ZMod 49) :
    cutWeight (4*n+3) u = cutWeight (4*(n%12)+3) u := by
  unfold cutWeight
  split_ifs
  · exact momentPower_reduces n _
  · rfl

#print axioms cutWeight_reduces
#print axioms fermatPair
#print axioms momentPower_reduces
end APEX.PXP.SevenMomentClasses
