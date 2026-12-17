import Mathlib

/-!
# A131454: finite exponential-moment certificate modulo 125

Research draft: NOT yet compiled in the pinned APEX Lean toolchain.
No new axioms or admitted proofs. The finite arithmetic was independently checked
in Python. The connection to the integer recurrence and the general Hurwitz-ring
theorem are documented in the accompanying proof note, not claimed kernel-checked.
-/

namespace APEX.PXP.A131454
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000

abbrev R := ZMod 125
abbrev Weights := List (R × R)

def moment (w : Weights) (n : ℕ) : R :=
  (w.map (fun p => p.2 * p.1 ^ n)).sum

def conv (u v : Weights) : Weights :=
  u.flatMap (fun p => v.map (fun q => (p.1 + q.1, p.2 * q.2)))

def f : Weights := [(0,63),(58,47),(69,47),(56,47),(67,47)]
def b : Weights := [(1,92),(4,42),(22,106),(38,62),(41,34),(57,119),
  (68,6),(84,91),(87,63),(103,19),(121,83),(124,33)]
def g : Weights := [(1,94),(124,31),(57,108),(68,17)]

theorem base_pow (t : R) : t ^ 103 = t ^ 3 := by
  fin_cases t <;> decide

theorem power_shift (t : R) (n : ℕ) : t ^ (n + 3 + 100) = t ^ (n + 3) := by
  calc
    t ^ (n + 3 + 100) = t ^ n * t ^ 103 := by rw [← pow_add]; congr 1 <;> omega
    _ = t ^ n * t ^ 3 := by rw [base_pow]
    _ = t ^ (n + 3) := by rw [pow_add]

theorem moment_period (w : Weights) (n : ℕ) :
    moment w (n + 3 + 100) = moment w (n + 3) := by
  induction w with
  | nil => simp [moment]
  | cons p w ih =>
    simp only [moment, List.map_cons, List.sum_cons] at ih ⊢
    rw [power_shift, ih]

theorem extend103 (u v : ℕ → R)
    (hu : ∀ n, u (n + 3 + 100) = u (n + 3))
    (hv : ∀ n, v (n + 3 + 100) = v (n + 3))
    (h : ∀ n : Fin 103, u n.val = v n.val) : ∀ n, u n = v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 103
    · exact h ⟨n, hn⟩
    · have he : n = (n - 103) + 3 + 100 := by omega
      calc
        u n = u ((n - 103) + 3) := by
          conv_lhs => rw [he, hu]
        _ = v ((n - 103) + 3) := ih _ (by omega)
        _ = v n := by
          conv_rhs => rw [he, hv]

theorem convolution_certificate : ∀ n : Fin 103,
    moment (conv f b) n.val = moment g n.val := by
  intro n
  fin_cases n <;> decide

theorem convolution_moments (n : ℕ) :
    moment (conv f b) n = moment g n :=
  extend103 _ _ (moment_period _) (moment_period _) convolution_certificate n

def fExpected (n : ℕ) : R :=
  if n = 0 then 1 else if n % 4 = 0 then 63 * (-4) ^ (n / 4) else 0
def gExpected (n : ℕ) : R := if n % 4 = 3 then 1 else 0
def poly (n : ℕ) : R :=
  1 + 70 * (n : R) + 200 * (n : R) * ((n : R) - 1)
def bExpected (n : ℕ) : R := if n % 4 = 3 then poly (n / 4) else 0

theorem poly_period (n : ℕ) : poly (n+25) = poly n := by
  have hz : (125 : R) = 0 := by decide
  calc
    poly (n+25) = poly n + (125 : R) * (974 + 80 * (n : R)) := by
      simp only [poly, Nat.cast_add, Nat.cast_ofNat]
      ring
    _ = poly n := by rw [hz, zero_mul, add_zero]

theorem fExpected_period (n : ℕ) :
    fExpected (n+3+100) = fExpected (n+3) := by
  have hpow : (-4 : R)^25 = 1 := by decide
  simp only [fExpected, if_neg (show n+3+100 ≠ 0 by omega),
    if_neg (show n+3 ≠ 0 by omega),
    show (n+3+100)%4 = (n+3)%4 by omega,
    show (n+3+100)/4 = (n+3)/4+25 by omega, pow_add, hpow, mul_one]

theorem gExpected_period (n : ℕ) :
    gExpected (n+3+100) = gExpected (n+3) := by
  simp only [gExpected, show (n+3+100)%4 = (n+3)%4 by omega]

theorem bExpected_period (n : ℕ) :
    bExpected (n+3+100) = bExpected (n+3) := by
  simp only [bExpected, show (n+3+100)%4 = (n+3)%4 by omega,
    show (n+3+100)/4 = (n+3)/4+25 by omega, poly_period]

theorem f_certificate : ∀ n : Fin 103, moment f n.val = fExpected n.val := by
  intro n
  fin_cases n <;> decide

theorem g_certificate : ∀ n : Fin 103, moment g n.val = gExpected n.val := by
  intro n
  fin_cases n <;> decide

theorem b_certificate : ∀ n : Fin 103, moment b n.val = bExpected n.val := by
  intro n
  fin_cases n <;> decide

theorem f_moments (n : ℕ) : moment f n = fExpected n :=
  extend103 _ _ (moment_period _) fExpected_period f_certificate n

theorem g_moments (n : ℕ) : moment g n = gExpected n :=
  extend103 _ _ (moment_period _) gExpected_period g_certificate n

theorem b_moments (n : ℕ) : moment b n = bExpected n :=
  extend103 _ _ (moment_period _) bExpected_period b_certificate n

/-- The arithmetic transfer multiplies the modulus by four, even when n+1 is not a unit. -/
theorem pxp_transfer (n a c k : ℤ)
    (ha : a = 1+70*n+200*n*(n-1)+1000*k)
    (hc : c = 4*(n+1)*a) :
    c = 4*(n+1)*(1+70*n+200*n*(n-1)) + 4000*((n+1)*k) := by
  rw [hc, ha]
  ring

#print axioms convolution_moments
#print axioms f_moments
#print axioms g_moments
#print axioms b_moments
#print axioms pxp_transfer

end APEX.PXP.A131454
