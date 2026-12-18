import APEX.PXP.BalaSmallClassification
import APEX.PXP.BalaOddExamples

namespace APEX.PXP.BalaExactPeriod
open Finset ExactPeriod BalaGaussianModes BalaDescentCuts FiniteModeWindow

theorem gaussian_frobenius_split (p : ℕ) (hp : p.Prime) (hsplit : p % 4 = 1)
    (b : QuadraticAlgebra (ZMod p) (-1) 0) : b^(p) = b := by
  let A := QuadraticAlgebra (ZMod p) (-1) 0
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP A p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    ext
    · exact ZMod.natCast_self p
    · rfl)
  let f : ZMod p →+* A := algebraMap _ _
  let i : A := QuadraticAlgebra.omega
  have hi : i^4 = 1 := by
    have H : i^2 = -1 := by
      rw [pow_two]
      change QuadraticAlgebra.omega * QuadraticAlgebra.omega = (-1 : A)
      rw [QuadraticAlgebra.omega_mul_omega_eq_mk]
      ext <;> simp [A] <;> rfl
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, H]
    simp
  have he : i^(p) = i := by
    let k := p/4
    calc
      i^p = i^(4*k+1) := congrArg (fun n : ℕ => i^n) (by dsimp [k]; omega)
      _ = i := by rw [pow_succ, pow_mul, hi, one_pow, one_mul]
  have hx : b = f b.re + f b.im*i := by
    ext <;> simp [f,i,A]
  calc
    b^(p) = (f b.re + f b.im*i)^(p) := congrArg (·^(p)) hx
    _ = f b.re + f b.im*i := by
      rw [add_pow_char (p := p), mul_pow, he, ← map_pow, ← map_pow,
        ZMod.pow_card, ZMod.pow_card]
    _ = b := hx.symm

theorem gaussian_mode_reduces_split (p s : ℕ) (hp : p.Prime) (hsplit : p % 4 = 1)
    (b : QuadraticAlgebra (ZMod (p^(s+1))) (-1) 0) :
    (p : QuadraticAlgebra (ZMod (p^(s+1))) (-1) 0) ∣ b^(p)-b := by
  let _ : Fact p.Prime := ⟨hp⟩
  let c := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero s)) (ZMod p)
  let f : QuadraticAlgebra (ZMod (p^(s+1))) (-1) 0 →+*
      QuadraticAlgebra (ZMod p) (-1) 0 := {
    toFun z := ⟨c z.re, c z.im⟩
    map_one' := by ext <;> first | exact map_one c | exact map_zero c
    map_zero' := by ext <;> simp
    map_add' _ _ := by ext <;> simp
    map_mul' _ _ := by ext <;> simp }
  let d := b^(p)-b
  have hd : f d = 0 := by
    simp only [d,map_sub,map_pow]
    rw [gaussian_frobenius_split p hp hsplit, sub_self]
  have H (a : ZMod (p^(s+1))) (ha : c a = 0) : (p : ZMod (p^(s+1))) ∣ a := by
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective a
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha
    obtain ⟨z,hz⟩ := ha
    use (z : ZMod (p^(s+1)))
    rw [hz, Int.cast_mul, Int.cast_natCast]
  obtain ⟨x,hx⟩ := H d.re (congrArg QuadraticAlgebra.re hd)
  obtain ⟨y,hy⟩ := H d.im (congrArg QuadraticAlgebra.im hd)
  use ⟨x,y⟩
  ext <;> simpa using ‹_›

theorem odd_prime_power_split_shift (p s : ℕ) (hp : p.Prime) (hsplit : p % 4 = 1) :
    Tail (oddResidue (p^(s+1))) ((s+1)/4) (((p-1)/4)*p^s) := by
  have h₂ : p ≠ 2 := by omega
  let r := s+1
  let m := p^r
  let _ : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  let A := QuadraticAlgebra (ZMod m) (-1) 0
  let _ : Fintype A := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (-1 : ZMod m) 0).symm
  have hz : (m : A) = 0 := by
    ext
    · exact ZMod.natCast_self m
    · rfl
  let f : ZMod m →+* A := algebraMap _ _
  let h : A := f ((2 : ZMod m)⁻¹)
  have hc₂ := prime_pow_coprime_two p r hp h₂
  have hh : 2*h = 1 := by
    change (2 : A) * f ((2 : ZMod m)⁻¹) = 1
    rw [show (2 : A) = f 2 by exact (map_ofNat f 2).symm, ← map_mul]
    simpa [f] using congrArg f (ZMod.coe_mul_inv_eq_one 2 hc₂)
  let i : A := QuadraticAlgebra.omega
  have hi : i^2 = -1 := by
    rw [pow_two]
    change QuadraticAlgebra.omega * QuadraticAlgebra.omega = (-1 : A)
    rw [QuadraticAlgebra.omega_mul_omega_eq_mk]
    ext <;> simp [A] <;> rfl
  obtain ⟨w, hw⟩ := gaussian_modes_weighted p r hp hz h i hh hi
  let L := p-1
  let d := (L/4)*p^s
  have hd : 4*d = L*p^s := by
    dsimp [d]
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' (show 4 ∣ L by dsimp [L]; omega)]
  intro n hn
  have hnr : r ≤ 4*n+3 := by dsimp [r] at *; omega
  have hpL : 0 < L := by
    dsimp [L]
    have H := hp.two_le
    omega
  have hkill (b : A) : b^(4*n+3)*(b^(4*d)-1) = 0 := by
    rw [hd, ← Nat.add_sub_of_le hnr]
    have hv (k : ℕ) :
        b^(r+k)*(b^(L*p^s)-1) = 0 := by
      have hb : (p : A) ∣ b^(L+1)-b := by
        rw [show L+1=p by omega]
        exact gaussian_mode_reduces_split p s hp hsplit b
      have H := stabilized_mode_pow p s L hp (by rw [← Nat.cast_pow]; exact hz) hpL b hb
      rw [pow_add]
      linear_combination b^k*H
    exact hv _
  change oddResidue m (n+d) = oddResidue m n
  rw [oddResidue_eq m hc₂, oddResidue_eq m hc₂]
  suffices (balaCoeff (n+d) : A) = (balaCoeff n : A) from
    congrArg QuadraticAlgebra.re this
  rw [hw, hw]
  unfold modes
  apply sum_congr rfl
  intro b _
  have H := hkill b
  rw [pow_add] at H
  simp only [pow_add, ← pow_mul]
  linear_combination w b*H

#print axioms odd_prime_power_split_shift

theorem split_shift_pos (p s : ℕ) (hp : p.Prime) (hs : p%4=1) :
    0 < (p-1)/4*p^s := by
  apply Nat.mul_pos
  · have := hp.two_le
    exact Nat.div_pos (by omega) (by decide)
  · exact pow_pos hp.pos _

/-- Smaller divisor search in the split case, with no change to the exact
preperiod produced by the uniform algorithm. -/
theorem split_exact_period_dvd (p s : ℕ) (hp : p.Prime) (hs : p%4=1) :
    oddSmallPeriod p s ∣ (p-1)/4*p^s := by
  have h₂ : p ≠ 2 := by omega
  exact (exactPeriod_dvd_iff (odd_prime_power_small_shift p s hp h₂)
    (oddSmallBound_pos p s hp h₂)).1 (odd_prime_power_split_shift p s hp hs)

theorem split_exact_preperiod (p s : ℕ) (hp : p.Prime) (hs : p%4=1) :
    exactPreperiod (oddResidue (p^(s+1))) ((s+1)/4) ((p-1)/4*p^s) =
      oddSmallPreperiod p s := by
  have h₂ : p ≠ 2 := by omega
  exact exactPreperiod_from_verified_shift _ _ _ _
    (odd_prime_power_small_shift p s hp h₂)
    (odd_prime_power_split_shift p s hp hs)
    (oddSmallBound_pos p s hp h₂) (split_shift_pos p s hp hs)

#print axioms split_exact_period_dvd
#print axioms split_exact_preperiod

theorem prime_shift_exact {A : Type*} [DecidableEq A] (x : ℕ → A)
    (T : ℕ) (hTp : T.Prime) (hT : Tail x 0 T) (hob : x 1 ≠ x 0) (S d : ℕ) :
    Tail x S d ↔ T ∣ d := by
  let k := exactPeriod x 0 T
  have H (j : ℕ) := exactPeriod_dvd_iff (d := j) hT hTp.pos
  have hk : k ∣ T := (H T).1 hT
  have he : k = T := by
    rcases (Nat.dvd_prime hTp).1 hk with h|h
    · have h1 := (exactPeriod_dvd_iff (d := 1) hT hTp.pos).2 (by change k ∣ 1; simp [h])
      exact (hob (h1 0 le_rfl)).elim
    · exact h
  constructor
  · intro h
    by_cases hd : d = 0
    · simp [hd]
    · have H' := (H d).1 (tail_transfer hT hTp.pos h)
      simpa only [show exactPeriod x 0 T = k from rfl, he] using H'
  · rintro ⟨j,rfl⟩
    exact tail_mono (tail_mul hT j) (Nat.zero_le S)

theorem split_mod13_exact (S d : ℕ) : Tail (oddResidue 13) S d ↔ 3 ∣ d := by
  refine prime_shift_exact _ 3 (by decide)
    (odd_prime_power_split_shift 13 0 (by decide) (by decide)) ?_ S d
  change oddResidue 13 1 ≠ oddResidue 13 0
  rw [← oddTable_correct 13 2 0 (by decide) (by decide) (by decide),
    ← oddTable_correct 13 2 1 (by decide) (by decide) (by decide)]
  decide

theorem split_mod25_exact (S d : ℕ) : Tail (oddResidue 25) S d ↔ 5 ∣ d := by
  refine prime_shift_exact _ 5 (by decide)
    (odd_prime_power_split_shift 5 1 (by decide) (by decide)) ?_ S d
  change oddResidue 25 1 ≠ oddResidue 25 0
  rw [← oddTable_correct 25 2 0 (by decide) (by decide) (by decide),
    ← oddTable_correct 25 2 1 (by decide) (by decide) (by decide)]
  decide

#print axioms split_mod13_exact
#print axioms split_mod25_exact
end APEX.PXP.BalaExactPeriod
