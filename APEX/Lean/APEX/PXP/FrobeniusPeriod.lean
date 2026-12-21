import APEX.PXP.HannaSqrt

/-!
# APEX-PXP-25: Frobenius derivation and period bounds modulo primes

In the Hurwitz ring over `ZMod p` the `p^e`-fold shift `S^{p^e}` is again a derivation
(general Leibniz rule + `p ∣ C(p^e, i)` for `0 < i < p^e`).  Hence for `q = p^e` the set
`K_q = {a | S^q a = S a}` (sequences with `a (n + q - 1) = a n` for `n ≥ 1`) is a subring.

Applications (odd prime `p`; `q = p` if `p ≡ 1 mod 4`, `q = p^2` otherwise):
* `f = cos x cosh x - sin x sinh x` lies in `K_q`, hence so does `g ≡ f^{(p-1)/2}`:
  `A185071(n + (q-1)/2) ≡ A185071(n) (mod p)` for `n ≥ 1`;
* `h = cos x - sin x sinh x` lies in `K_q`, hence so does `h^{-1} ≡ h^{p-1}`:
  `A227051(n + (q-1)/2) ≡ A227051(n) (mod p)` for `n ≥ 1`.
Numerically these periods are exact for all `p < 45` except `p = 5`.
-/

namespace APEX.PXP.FrobeniusPeriod

open Finset
open scoped BigOperators
open APEX.PXP.HurwitzPeriodicity
open APEX.PXP.DescentSignature
open APEX.PXP.DescentSignature.Hur
open APEX.PXP.HannaSqrt

section Leibniz
variable {R : Type} [CommRing R]

/-- `N`-fold shift. -/
def shN (N : ℕ) (a : Hur R) : Hur R := ofSeq fun n => a (n + N)

@[simp] theorem shN_apply (N : ℕ) (a : Hur R) (n : ℕ) : shN N a n = a (n + N) := rfl

theorem shN_zero (a : Hur R) : shN 0 a = a := rfl

theorem shN_succ (N : ℕ) (a : Hur R) : shN (N + 1) a = sh (shN N a) := by
  funext n; simp only [shN_apply, sh_apply]; rw [Nat.add_right_comm, Nat.add_assoc]

theorem shN_one (a : Hur R) : shN 1 a = sh a := rfl

/-- The shift as an additive map. -/
def shA : Hur R →+ Hur R where
  toFun := sh
  map_zero' := rfl
  map_add' _ _ := rfl

theorem shA_apply (a : Hur R) : shA a = sh a := rfl

/-- General Leibniz rule for the iterated shift. -/
theorem shN_mul (N : ℕ) (a b : Hur R) :
    shN N (a * b) = ∑ i ∈ range (N + 1), N.choose i • (shN i a * shN (N - i) b) := by
  induction N with
  | zero => simp [shN_zero]
  | succ N ih =>
    rw [shN_succ, ih, ← shA_apply, map_sum]
    simp only [map_nsmul, shA_apply, sh_mul, ← shN_succ, smul_add, Finset.sum_add_distrib]
    rw [Finset.sum_choose_succ_nsmul (fun i j => shN i a * shN j b) N]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show N - i + 1 = N + 1 - i by omega]

end Leibniz

section Frobenius
variable {p : ℕ} [hp : Fact p.Prime]

theorem p_nsmul_eq_zero (x : Hur (ZMod p)) : p • x = 0 := by
  funext n
  change p • x n = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem choose_nsmul_eq_zero (e i : ℕ) (h0 : i ≠ 0) (h1 : i < p ^ e) (x : Hur (ZMod p)) :
    (p ^ e).choose i • x = 0 := by
  obtain ⟨c, hc⟩ := hp.out.dvd_choose_pow h0 h1.ne
  rw [hc, mul_comm, mul_nsmul, p_nsmul_eq_zero] <;> simp

/-- **Frobenius derivation.** Over `ZMod p`, `S^{p^e}` is a derivation of the Hurwitz ring. -/
theorem shN_pow_mul (e : ℕ) (a b : Hur (ZMod p)) :
    shN (p ^ e) (a * b) = shN (p ^ e) a * b + a * shN (p ^ e) b := by
  rw [shN_mul, Finset.sum_range_succ, Finset.sum_eq_single 0]
  · simp [shN_zero, add_comm]
  · intro i hi h0
    have := Finset.mem_range.mp hi
    exact choose_nsmul_eq_zero e i h0 this _
  · intro h; exact absurd (Finset.mem_range.mpr (pow_pos hp.out.pos e)) h

/-- The kernel `K_q = {a | S^q a = S a}`. -/
def InK (q : ℕ) (a : Hur (ZMod p)) : Prop := shN q a = sh a

theorem inK_one (e : ℕ) : InK (p := p) (p ^ e) 1 := by
  funext n
  simp only [shN_apply, sh_apply, Hur.one_apply]
  have : n + p ^ e ≠ 0 := by have := pow_pos hp.out.pos e; omega
  rw [if_neg this, if_neg (Nat.succ_ne_zero n)]

theorem inK_mul (e : ℕ) {a b : Hur (ZMod p)} (ha : InK (p ^ e) a) (hb : InK (p ^ e) b) :
    InK (p ^ e) (a * b) := by
  unfold InK at *
  rw [shN_pow_mul, ha, hb, sh_mul]

theorem inK_pow (e : ℕ) {a : Hur (ZMod p)} (ha : InK (p ^ e) a) (k : ℕ) :
    InK (p ^ e) (a ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact inK_one e
  | succ k ih => rw [pow_succ]; exact inK_mul e ih ha

/-- Members of `K_q` are periodic with period `q - 1` from index `1` on. -/
theorem inK_periodic {q : ℕ} (hq : 1 ≤ q) {a : Hur (ZMod p)} (ha : InK q a) (n : ℕ) (hn : 1 ≤ n) :
    a (n + (q - 1)) = a n := by
  have := congrFun ha (n - 1)
  simp only [shN_apply, sh_apply] at this
  rw [show n - 1 + q = n + (q - 1) by omega, show n - 1 + 1 = n by omega] at this
  exact this

end Frobenius

/-! ## `(-4)^t = 1` -/

theorem fco_add_four_mul (j t : ℕ) : fco (j + 4 * t) = (-4) ^ t * fco j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show j + 4 * (t + 1) = (j + 4 * t) + 4 by ring, fco_add_four, ih]; ring

theorem fB_add_four_mul (p : ℕ) (j t : ℕ) (ht : ((-4 : ℤ) : ZMod p) ^ t = 1) :
    (fB (j + 4 * t) : ZMod p) = (fB j : ZMod p) := by
  obtain ⟨q, r, hr, rfl⟩ := decomp j
  have h3 : (4 * q + r + 4 * t) % 4 = r := by omega
  have h4 : (4 * q + r + 4 * t) / 4 = q + t := by omega
  have h3' : (4 * q + r) % 4 = r := by omega
  have h4' : (4 * q + r) / 4 = q := by omega
  push_cast at ht
  interval_cases r <;> simp only [fB, h3, h4, h3', h4'] <;> push_cast <;> (try rw [pow_add, ht]) <;> simp

section Odd
variable {p : ℕ} [hp : Fact p.Prime]

theorem odd_prime (hp2 : p ≠ 2) : p % 2 = 1 :=
  (hp.out.eq_two_or_odd).resolve_left hp2

theorem two_ne_zero_of_odd (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)

/-- For odd `p`: `(-4)^((p^2-1)/4) = 1` in `ZMod p`. -/
theorem neg_four_pow_sq (hp2 : p ≠ 2) : ((-4 : ZMod p)) ^ ((p ^ 2 - 1) / 4) = 1 := by
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by have := odd_prime hp2; omega⟩
  obtain ⟨s, hs⟩ : Even (m * (m + 1)) := Nat.even_mul_succ_self m
  have ht : (p ^ 2 - 1) / 4 = m * (m + 1) := by
    subst hm
    have : (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) := by
      rw [show (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 by ring]; omega
    rw [this]; omega
  rw [ht, show ((-4 : ZMod p)) = (-1) * 2 ^ 2 by ring, mul_pow, hs, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul, ← pow_mul]
  have h2 : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one (two_ne_zero_of_odd hp2)
  have : 2 * (2 * s) = (p - 1) * (m + 1) := by
    have : 2 * s = m * (m + 1) := by omega
    rw [this, hm]; simp; ring
  rw [this, pow_mul, h2, one_pow]

/-- For `p ≡ 1 (mod 4)`: `(-4)^((p-1)/4) = 1` in `ZMod p`. -/
theorem neg_four_pow_one_mod_four (h1 : p % 4 = 1) : ((-4 : ZMod p)) ^ ((p - 1) / 4) = 1 := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨i, hi⟩ : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have hi2 : i * i = -1 := hi.symm
  have h4 : ((-4 : ZMod p)) = (1 + i) ^ 4 := by linear_combination (-(i * i + 4 * i + 5)) * hi2
  have hne : (1 + i) ≠ 0 := by
    intro h
    have : i = -1 := by linear_combination h
    rw [this] at hi2
    exact two_ne_zero_of_odd hp2 (by linear_combination hi2)
  rw [h4, ← pow_mul, show 4 * ((p - 1) / 4) = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hne

/-- `f ∈ K_q` whenever `4 ∣ q - 1` and `(-4)^((q-1)/4) = 1`. -/
theorem fco_inK {q : ℕ} (hq : 1 ≤ q) (h4 : (q - 1) % 4 = 0)
    (ht : ((-4 : ZMod p)) ^ ((q - 1) / 4) = 1) : InK (p := p) q (red p fco) := by
  funext n
  simp only [shN_apply, sh_apply]
  change ((fco (n + q) : ℤ) : ZMod p) = ((fco (n + 1) : ℤ) : ZMod p)
  rw [show n + q = (n + 1) + 4 * ((q - 1) / 4) by omega, fco_add_four_mul]
  push_cast; rw [ht, one_mul]

theorem fB_inK {q : ℕ} (hq : 1 ≤ q) (h4 : (q - 1) % 4 = 0)
    (ht : ((-4 : ZMod p)) ^ ((q - 1) / 4) = 1) : InK (p := p) q (red p fB) := by
  funext n
  simp only [shN_apply, sh_apply]
  change ((fB (n + q) : ℤ) : ZMod p) = ((fB (n + 1) : ℤ) : ZMod p)
  rw [show n + q = (n + 1) + 4 * ((q - 1) / 4) by omega]
  exact fB_add_four_mul p _ _ (by push_cast; exact ht)

/-- The Frobenius exponent: `q = p` for `p ≡ 1 (mod 4)`, else `q = p^2`. -/
def qOf (p : ℕ) : ℕ := if p % 4 = 1 then p ^ 1 else p ^ 2

theorem qOf_spec (hp2 : p ≠ 2) :
    ∃ e, qOf p = p ^ e ∧ 1 ≤ qOf p ∧ (qOf p - 1) % 4 = 0 ∧
      ((-4 : ZMod p)) ^ ((qOf p - 1) / 4) = 1 := by
  have h2 := hp.out.two_le
  unfold qOf
  split
  · rename_i h1
    refine ⟨1, rfl, by simp; omega, by simp; omega, by simpa using neg_four_pow_one_mod_four h1⟩
  · rename_i h1
    have hodd : p % 2 = 1 := odd_prime hp2
    refine ⟨2, rfl, Nat.one_le_pow _ _ (by omega), ?_, neg_four_pow_sq hp2⟩
    obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
    rw [show (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 by ring]; omega

/-- **A185071 modulo `p`:** period divides `(q-1)/2` from `n = 1` on. -/
theorem hanna_period_mod_p (hp2 : p ≠ 2) (n : ℕ) (hn : 1 ≤ n) :
    (a (n + (qOf p - 1) / 2) : ZMod p) = (a n : ZMod p) := by
  obtain ⟨e, he, hq1, hq4, ht⟩ := qOf_spec (p := p) hp2
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by have := odd_prime hp2; omega⟩
  have hF := fco_inK (p := p) hq1 hq4 ht
  have hG : InK (p := p) (qOf p) (red p g) := by
    have e1 := hanna_odd_formula k
    rw [← hk] at e1
    rw [e1, he]; rw [he] at hF; exact inK_pow e hF k
  have := inK_periodic hq1 hG (2 * n) (by omega)
  change ((g (2 * n + (qOf p - 1)) : ℤ) : ZMod p) = ((g (2 * n) : ℤ) : ZMod p) at this
  unfold a
  rw [show 2 * (n + (qOf p - 1) / 2) = 2 * n + (qOf p - 1) by omega]
  exact this

/-- **A227051 modulo `p`:** period divides `(q-1)/2` from `n = 1` on. -/
theorem A227051_period_mod_p (hp2 : p ≠ 2) (n : ℕ) (hn : 1 ≤ n) :
    (gB (2 * (n + (qOf p - 1) / 2)) : ZMod p) = (gB (2 * n) : ZMod p) := by
  obtain ⟨e, he, hq1, hq4, ht⟩ := qOf_spec (p := p) hp2
  have hF := fB_inK (p := p) hq1 hq4 ht
  have hinv : red p gB = red p fB ^ (p - 1) := by
    have h := redB_inv p
    have hm : red p fB ^ p = 1 := pow_modulus p hp.out.pos _ (by simp [red, ofSeq, fB_zero])
    have hp1 : p = (p - 1) + 1 := by have := hp.out.two_le; omega
    calc red p gB = red p gB * red p fB ^ p := by rw [hm, mul_one]
      _ = red p gB * (red p fB ^ (p - 1) * red p fB) := by rw [← pow_succ, ← hp1]
      _ = (red p fB * red p gB) * red p fB ^ (p - 1) := by ring
      _ = _ := by rw [h, one_mul]
  have hG : InK (p := p) (qOf p) (red p gB) := by
    rw [hinv, he]; rw [he] at hF; exact inK_pow e hF _
  have := inK_periodic hq1 hG (2 * n) (by omega)
  change ((gB (2 * n + (qOf p - 1)) : ℤ) : ZMod p) = ((gB (2 * n) : ℤ) : ZMod p) at this
  rw [show 2 * (n + (qOf p - 1) / 2) = 2 * n + (qOf p - 1) by omega]
  exact this

end Odd

#print axioms shN_mul
#print axioms shN_pow_mul
#print axioms inK_pow
#print axioms neg_four_pow_sq
#print axioms neg_four_pow_one_mod_four
#print axioms hanna_period_mod_p
#print axioms A227051_period_mod_p

end APEX.PXP.FrobeniusPeriod
