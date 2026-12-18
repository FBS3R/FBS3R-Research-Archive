import APEX.PXP.BalaOddWindow
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic

namespace APEX.PXP.BalaExactPeriod
open Finset ExactPeriod BalaGaussianModes BalaDescentCuts FiniteModeWindow HurwitzModes HurwitzGroupAlgebra

theorem pow_lift_sub {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime)
    (x y : R) (hxy : (p : R) ∣ x-y) (s : ℕ) :
    (p : R)^(s+1) ∣ x^(p^s)-y^(p^s) := by
  induction s with
  | zero => simpa using hxy
  | succ s ih =>
    obtain ⟨z,hz⟩ := ih
    let a := y^(p^s)
    let u := (p : R)^(s+1)*z
    have H : x^(p^s) = a+u := by dsimp [a,u]; linear_combination hz
    obtain ⟨v,hv⟩ := (Commute.all a u).exists_add_pow_prime_eq hp
    rw [pow_succ p s, pow_mul, pow_mul, H, hv]
    have he : s+1+1 ≤ (s+1)*p := by
      have hh := Nat.mul_le_mul_left (s+1) hp.two_le
      omega
    use (p : R)^((s+1)*p-(s+1+1))*z^p + a*z*v
    dsimp [u]
    rw [mul_pow, ← pow_mul (p : R) (s+1) p, show (p : R)^((s+1)*p) =
      (p : R)^(s+1+1)*(p : R)^((s+1)*p-(s+1+1)) by
        rw [← pow_add, Nat.add_sub_of_le he]]
    ring

theorem stabilized_mode_pow {R : Type*} [CommRing R] (p s L : ℕ) (hp : p.Prime)
    (hz : (p : R)^(s+1) = 0) (hL : 0 < L)
    (b : R) (hb : (p : R) ∣ b^(L+1)-b) :
    b^(s+1)*(b^(L*p^s)-1) = 0 := by
  obtain ⟨w, hw⟩ := hb
  have hn : (b*(1-b^L))^(s+1) = 0 := by
    rw [show b*(1-b^L) = -(p : R)*w by rw [pow_succ] at hw; linear_combination -hw,
      mul_pow, neg_pow, hz]
    simp
  obtain ⟨v,hv⟩ := sub_dvd_pow_sub_pow (1-b^L) 1 (s+1)
  have he : b^(s+1) = b^(s+1+1) * (b^(L-1)*v) := by
    have h₁ := congrArg (b^(s+1)*·) hv
    rw [mul_pow] at hn
    simp only [one_pow, show 1 - b^L - 1 = -b^L by ring, mul_sub, mul_one] at h₁
    rw [hn] at h₁
    rw [show b^L = b^(L-1)*b by rw [← pow_succ]; congr 1; omega] at h₁
    rw [pow_succ b (s+1)]
    linear_combination -h₁
  have hh (k : ℕ) : b^(s+1+k) ∣ b^(s+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨z,hz'⟩ := ih
      use z*(b^(L-1)*v)
      calc
        b^(s+1) = b^(s+1+k)*z := hz'
        _ = b^(s+1)*b^k*z := by rw [pow_add]
        _ = b^(s+1+1)*(b^(L-1)*v)*b^k*z := by
          exact congrArg (fun t => t*b^k*z) he
        _ = b^(s+1+(k+1))*(z*(b^(L-1)*v)) := by
          rw [pow_add b (s+1) (k+1), pow_succ b k, pow_succ b (s+1)]
          ring
  obtain ⟨z,hz'⟩ := hh (p^s)
  obtain ⟨q,hq⟩ := pow_lift_sub p hp (b^(L+1)) b ⟨w,hw⟩ s
  rw [hz, zero_mul, ← pow_mul, Nat.add_mul, one_mul, pow_add] at hq
  rw [hz', pow_add]
  linear_combination b^(s+1)*z*hq

#print axioms pow_lift_sub
#print axioms stabilized_mode_pow

theorem four_dvd_square_sub_one (p : ℕ) (hp : p.Prime) (h₂ : p ≠ 2) :
    4 ∣ p^2-1 := by
  have ho : p % 2 = 1 := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two h₂; omega
  have hr : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have he : p^2 % 4 = 1 := by
    rw [pow_two, Nat.mul_mod p p 4]
    rcases hr with h|h <;> simp [h]
  have hl := hp.two_le
  have hh : 1 ≤ p^2 := Nat.one_le_of_lt (pow_pos hp.pos _)
  omega

theorem gaussian_frobenius_square (p : ℕ) (hp : p.Prime) (h₂ : p ≠ 2)
    (b : QuadraticAlgebra (ZMod p) (-1) 0) : b^(p^2) = b := by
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
  have he : i^(p^2) = i := by
    obtain ⟨k,hk⟩ := four_dvd_square_sub_one p hp h₂
    have hpos : 1 ≤ p^2 := Nat.one_le_of_lt (pow_pos hp.pos _)
    rw [show p^2 = 4*k+1 by omega, pow_succ, pow_mul, hi, one_pow, one_mul]
  have hx : b = f b.re + f b.im*i := by
    ext <;> simp [f,i,A]
  calc
    b^(p^2) = (f b.re + f b.im*i)^(p^2) := congrArg (·^(p^2)) hx
    _ = f b.re + f b.im*i := by
      rw [add_pow_char_pow (p := p), mul_pow, he, ← map_pow, ← map_pow,
        ZMod.pow_card_pow, ZMod.pow_card_pow]
    _ = b := hx.symm

theorem gaussian_mode_reduces (p s : ℕ) (hp : p.Prime) (h₂ : p ≠ 2)
    (b : QuadraticAlgebra (ZMod (p^(s+1))) (-1) 0) :
    (p : QuadraticAlgebra (ZMod (p^(s+1))) (-1) 0) ∣ b^(p^2)-b := by
  let _ : Fact p.Prime := ⟨hp⟩
  let c := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero s)) (ZMod p)
  let f : QuadraticAlgebra (ZMod (p^(s+1))) (-1) 0 →+*
      QuadraticAlgebra (ZMod p) (-1) 0 := {
    toFun z := ⟨c z.re, c z.im⟩
    map_one' := by ext <;> first | exact map_one c | exact map_zero c
    map_zero' := by ext <;> simp
    map_add' _ _ := by ext <;> simp
    map_mul' _ _ := by ext <;> simp }
  let d := b^(p^2)-b
  have hd : f d = 0 := by
    simp only [d,map_sub,map_pow]
    rw [gaussian_frobenius_square p hp h₂, sub_self]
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

#print axioms gaussian_frobenius_square
#print axioms gaussian_mode_reduces
theorem gaussian_modes_weighted {R : Type*} [CommRing R] [Fintype R]
    (p r : ℕ) (hp : p.Prime) (hz : ((p^r : ℕ) : R) = 0)
    (h i : R) (hh : 2*h = 1) (hi : i^2 = -1) :
    ∃ w : R → R, ∀ n : ℕ, (balaCoeff n : R) =
      modes univ (fun b => w b*b^3) (fun b => b^4) n := by
  have hw : ∑ j, denW h j = 1 := by
    simp [Fin.sum_univ_succ, denW]
    linear_combination (2*h^2+h+1) * hh
  obtain ⟨q, ⟨hq, w, hwq⟩, _⟩ := prime_power_quotient_exists p r hp hz
    (denW h) (denB i) (numW h i) (numB i) hw
  have he (m : ℕ) : q (4*m+3) = (balaCoeff m : R) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have H := gaussian_quotient_rec h i hh hi q hq m
      have K := congrArg (Int.castRingHom R) (balaCoeff_rec m)
      change ((2 * balaCoeff m + ∑ k ∈ range m, ((4*m+3).choose (4*k+3) : ℤ) *
        (-4)^(m-k) * balaCoeff k : ℤ) : R) = ((2 : ℤ) : R) at K
      push_cast at K
      rw [sum_congr rfl (fun k hk => by rw [ih k (mem_range.mp hk)])] at H
      calc
        q (4*m+3) = h*(2*q (4*m+3)) := by linear_combination -q (4*m+3)*hh
        _ = h*(2*(balaCoeff m : R)) := by rw [add_right_cancel (H.trans K.symm)]
        _ = (balaCoeff m : R) := by linear_combination (balaCoeff m : R)*hh
  refine ⟨w, fun n => ?_⟩
  rw [← he, hwq]
  unfold expand modes
  apply sum_congr rfl
  intro b _
  simp only [id_eq, pow_add, pow_mul]
  ring


/-- A non-factorial positive period and a linear-in-exponent preperiod bound. -/
theorem odd_prime_power_small_shift (p s : ℕ) (hp : p.Prime) (h₂ : p ≠ 2) :
    Tail (oddResidue (p^(s+1))) ((s+1)/4) (((p^2-1)/4)*p^s) := by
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
  let L := p^2-1
  let d := (L/4)*p^s
  have hd : 4*d = L*p^s := by
    dsimp [d]
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' (four_dvd_square_sub_one p hp h₂)]
  intro n hn
  have hnr : r ≤ 4*n+3 := by dsimp [r] at *; omega
  have hpL : 0 < L := by
    dsimp [L]
    have H := Nat.pow_le_pow_left hp.two_le 2
    omega
  have hkill (b : A) : b^(4*n+3)*(b^(4*d)-1) = 0 := by
    rw [hd, ← Nat.add_sub_of_le hnr]
    have hv (k : ℕ) :
        b^(r+k)*(b^(L*p^s)-1) = 0 := by
      have hb : (p : A) ∣ b^(L+1)-b := by
        rw [show L+1=p^2 by omega]
        exact gaussian_mode_reduces p s hp h₂ b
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

#print axioms odd_prime_power_small_shift
end APEX.PXP.BalaExactPeriod
