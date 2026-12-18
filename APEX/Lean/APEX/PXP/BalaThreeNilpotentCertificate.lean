import APEX.PXP.BalaSharpLift
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
namespace APEX.PXP.ThreeNilpotentCertificate

def shifts : List (ZMod 9 × ZMod 9) :=
  [(0,0),(1,1),(-1,-1),(-1,1),(1,-1)]

/-- Coefficient of D² (D³)² with four mode choices; each contributes 2⁴=1. -/
def d8 (a b : ZMod 9) : ZMod 3 :=
  let positions := do
    let j ← shifts
    let k ← shifts
    let l ← shifts
    let m ← shifts
    pure (j.1+k.1+3*l.1+3*m.1,j.2+k.2+3*l.2+3*m.2)
  ((positions.filter (· = (a,b))).length : ZMod 3)

def coeff3 (x y : Fin 3) : ZMod 3 × ZMod 3 :=
  let a : ZMod 9 := 3 * x.val
  let b : ZMod 9 := 3 * y.val
  (d8 (a-1) b - d8 (a+1) b, d8 a (b-1) - d8 a (b+1))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 15000 in
theorem coeff3_exact :
    ∀ x y : Fin 3, coeff3 x y = if x=0 ∨ y=0 then (0,0) else ((x.val : ZMod 3), (y.val : ZMod 3)) := by
  decide

abbrev K := QuadraticAlgebra (ZMod 3) (-1) 0

def eta (x y : Fin 3) : K := ⟨x.val,y.val⟩

def nilCoefficient (x y : Fin 3) : K := ⟨(coeff3 x y).1,(coeff3 x y).2⟩

noncomputable def moment (k : ℕ) : K := ∑ x : Fin 3, ∑ y : Fin 3, nilCoefficient x y * eta x y ^ k

theorem nilCoefficient_eq (x y : Fin 3) :
    nilCoefficient x y = if x=0 ∨ y=0 then 0 else eta x y := by
  unfold nilCoefficient
  rw [coeff3_exact]
  split <;> rfl

theorem eta_four : ∀ x y : Fin 3, x ≠ 0 → y ≠ 0 → eta x y ^ 4 = -1 := by
  decide

theorem term_moment (s : ℕ) (hs : 0 < s) (x y : Fin 3) :
    nilCoefficient x y * eta x y ^ (4*s-1) =
      if x=0 ∨ y=0 then 0 else (-1 : K)^s := by
  rw [nilCoefficient_eq]
  split_ifs with h
  · rw [zero_mul]
  · have hx : x ≠ 0 := fun h' => h (Or.inl h')
    have hy : y ≠ 0 := fun h' => h (Or.inr h')
    rw [← pow_succ', show 4*s-1+1=4*s by omega, pow_mul, eta_four x y hx hy]

theorem moment_exact (s : ℕ) (hs : 0 < s) :
    moment (4*s-1) = (-1 : K)^s := by
  classical
  unfold moment
  simp_rw [term_moment s hs]
  simp [Fin.sum_univ_succ]
  have h : (3 : K) = 0 := by decide
  linear_combination ((-1 : K)^s)*h

#print axioms coeff3_exact
#print axioms moment_exact
end APEX.PXP.ThreeNilpotentCertificate
