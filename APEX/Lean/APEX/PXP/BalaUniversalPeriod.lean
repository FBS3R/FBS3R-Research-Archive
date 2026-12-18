import APEX.PXP.BalaTwoAdicShift
import Mathlib.Data.Nat.Factorization.Induction

namespace APEX.PXP.BalaUniversalPeriod
open APEX.PXP.BalaGaussianModes APEX.PXP.BalaTwoAdicShift

private theorem multiple_period (a : ℕ → ℤ) (m L N : ℕ)
    (hl : ∀ n, N ≤ n → a (n+L) ≡ a n [ZMOD m])
    (d n : ℕ) (hd : L ∣ d) (hn : N ≤ n) : a (n+d) ≡ a n [ZMOD m] := by
  obtain ⟨k, rfl⟩ := hd
  induction k with
  | zero => simp [Int.ModEq.refl]
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (hl _ (by omega)).trans ih

/-- All positive moduli, explicit uniform (not generally sharp) bounds. -/
theorem bala_all_moduli (m : ℕ) (hm : 0 < m) (n : ℕ) (hn : m^2 ≤ 4*n+3) :
    balaCoeff (n+(m^2).factorial) ≡ balaCoeff n [ZMOD m] := by
  induction m using Nat.recOnPrimeCoprime generalizing n with
  | zero => omega
  | prime_pow p r hp =>
    by_cases h : p=2
    · subst p
      apply (bala_power_two_shift_iff r n _).2
      apply Nat.dvd_factorial (by positivity)
      have H : (2:ℕ)^(r-1) ≤ 2^r := by exact Nat.pow_le_pow_right (by decide) (by omega)
      have H₂ : 2^r ≤ ((2:ℕ)^r)^2 := by
        exact Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _
      exact H.trans H₂
    · exact bala_odd_prime_power_period p r hp h n hn
  | coprime a b ha hb hcop iha ihb =>
    have hna : a^2 ≤ (a*b)^2 := Nat.pow_le_pow_left (by nlinarith only [ha,hb]) _
    have hnb : b^2 ≤ (a*b)^2 := Nat.pow_le_pow_left (by nlinarith only [ha,hb]) _
    push_cast
    apply (Int.modEq_and_modEq_iff_modEq_mul (m := (a : ℤ)) (n := (b : ℤ)) (by simpa using hcop)).mp
    constructor
    · exact multiple_period balaCoeff a (a^2).factorial n
        (fun k hk => iha (by omega) k (by omega)) _ n (Nat.factorial_dvd_factorial hna) le_rfl
    · exact multiple_period balaCoeff b (b^2).factorial n
        (fun k hk => ihb (by omega) k (by omega)) _ n (Nat.factorial_dvd_factorial hnb) le_rfl

#print axioms bala_all_moduli
end APEX.PXP.BalaUniversalPeriod
