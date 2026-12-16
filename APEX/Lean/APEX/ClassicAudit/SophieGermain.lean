import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.FLT.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-!
# Sophie Germain's theorem (first case of Fermat's Last Theorem)

**Theorem (Sophie Germain, c. 1823).** Let `p` be an odd prime such that `q = 2p + 1` is prime.
If `x^p + y^p + z^p = 0` in integers, then `p ∣ x y z`.  Equivalently, the *first case* of
Fermat's Last Theorem holds for `p`: there is no solution of `a^p + b^p = c^p` in positive
integers with `p ∤ a b c`.

This is a classical result (Legendre 1823, crediting Sophie Germain); it is formalized here from
first principles on top of Mathlib (Fermat's little theorem in `ZMod q`, unique factorization
in `ℤ`).  It does not prove Fermat's Last Theorem: the *second case* (`p ∣ abc`) is not covered.

Main results:
* `pow_mod_trichotomy`: for `q = 2p + 1` prime, every `a^p` is `0`, `1` or `-1` modulo `q`.
* `sophieGermain_coprime`: the theorem for pairwise coprime `x, y, z`.
* `sophieGermain`: the theorem for arbitrary integers.
* `flt_caseI_of_sophieGermain`: first case of FLT for such `p` (natural numbers, `a^p + b^p = c^p`).
* `flt_caseI_five`, `flt_caseI_eleven`, …: the instances `p = 5, 11, 23, 29, 41, 53, 83, 89`.
-/

namespace APEX.ClassicAudit.SophieGermain

open Finset

variable {p : ℕ}

/-- Fermat's little theorem consequence: for `q = 2p+1` prime, `a^p ∈ {0, 1, -1}` mod `q`. -/
theorem pow_mod_trichotomy (hq : (2 * p + 1).Prime) (hp : 0 < p) (a : ZMod (2 * p + 1)) :
    a ^ p = 0 ∨ a ^ p = 1 ∨ a ^ p = -1 := by
  haveI := Fact.mk hq
  by_cases ha : a = 0
  · left; rw [ha, zero_pow hp.ne']
  · right
    have h := ZMod.pow_card_sub_one_eq_one ha
    have e : 2 * p + 1 - 1 = p + p := by omega
    rw [e, pow_add] at h
    exact mul_self_eq_one_iff.mp h

lemma three_ne_zero' (hq : (2 * p + 1).Prime) (hp : 2 ≤ p) : (3 : ZMod (2 * p + 1)) ≠ 0 := by
  intro h
  have : ((3 : ℕ) : ZMod (2 * p + 1)) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

lemma one_ne_zero' (hp : 1 ≤ p) : (1 : ZMod (2 * p + 1)) ≠ 0 := by
  haveI : Fact (1 < 2 * p + 1) := ⟨by omega⟩
  exact one_ne_zero

/-- Three elements of `{0, ±1}` summing to `0` modulo `q ≥ 7`: one of them is `0`. -/
lemma three_signs (hq : (2 * p + 1).Prime) (hp : 2 ≤ p) {u v w : ZMod (2 * p + 1)}
    (hu : u = 0 ∨ u = 1 ∨ u = -1) (hv : v = 0 ∨ v = 1 ∨ v = -1) (hw : w = 0 ∨ w = 1 ∨ w = -1)
    (hs : u + v + w = 0) : u = 0 ∨ v = 0 ∨ w = 0 := by
  have h3 := three_ne_zero' hq hp
  have h1 := one_ne_zero' (p := p) (by omega)
  rcases hu with hu | hu | hu
  · exact Or.inl hu
  all_goals rcases hv with hv | hv | hv
  all_goals try exact Or.inr (Or.inl hv)
  all_goals rcases hw with hw | hw | hw
  all_goals try exact Or.inr (Or.inr hw)
  all_goals subst hu hv hw
  all_goals exfalso
  all_goals first
    | exact h3 (by linear_combination hs)
    | exact h3 (by linear_combination -hs)
    | exact h1 (by linear_combination hs)
    | exact h1 (by linear_combination -hs)

lemma intCast_eq_zero_iff (q : ℕ) (a : ℤ) : (a : ZMod q) = 0 ↔ (q : ℤ) ∣ a :=
  ZMod.intCast_zmod_eq_zero_iff_dvd a q

/-- One of `x, y, z` is divisible by `q` whenever `x^p + y^p + z^p ≡ 0 (mod q)`. -/
lemma q_dvd_one (hq : (2 * p + 1).Prime) (hp : 2 ≤ p) {x y z : ℤ}
    (h : ((2 * p + 1 : ℕ) : ℤ) ∣ x ^ p + y ^ p + z ^ p) :
    ((2 * p + 1 : ℕ) : ℤ) ∣ x ∨ ((2 * p + 1 : ℕ) : ℤ) ∣ y ∨ ((2 * p + 1 : ℕ) : ℤ) ∣ z := by
  rw [← intCast_eq_zero_iff] at h
  push_cast at h
  have hp0 : 0 < p := by omega
  have r := three_signs hq hp (pow_mod_trichotomy hq hp0 (x : ZMod (2 * p + 1)))
    (pow_mod_trichotomy hq hp0 (y : ZMod (2 * p + 1)))
    (pow_mod_trichotomy hq hp0 (z : ZMod (2 * p + 1))) h
  haveI := Fact.mk hq
  simp only [pow_eq_zero_iff hp0.ne', intCast_eq_zero_iff] at r
  exact r

/-- The cofactor `Φ(y, z) = Σ_{i<p} y^i (-z)^(p-1-i)`, with `(y + z) Φ = y^p + z^p` for odd `p`. -/
def Φ (p : ℕ) (y z : ℤ) : ℤ := ∑ i ∈ range p, y ^ i * (-z) ^ (p - 1 - i)

lemma Φ_mul (hp : Odd p) (y z : ℤ) : (y + z) * Φ p y z = y ^ p + z ^ p := by
  have h := geom_sum₂_mul y (-z) p
  rw [hp.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at h
  rw [Φ, mul_comm]; exact h

/-- `Φ(y, z) ≡ p y^(p-1) (mod y + z)`. -/
lemma Φ_sub_dvd (y z : ℤ) : (y + z) ∣ Φ p y z - p * y ^ (p - 1) := by
  have e : Φ p y z - p * y ^ (p - 1) =
      ∑ i ∈ range p, y ^ i * ((-z) ^ (p - 1 - i) - y ^ (p - 1 - i)) := by
    rw [Φ]
    have : (p : ℤ) * y ^ (p - 1) = ∑ i ∈ range p, y ^ i * y ^ (p - 1 - i) := by
      rw [sum_congr rfl (g := fun _ => y ^ (p - 1))]
      · simp
      · intro i hi
        rw [← pow_add]; congr 1; simp at hi; omega
    rw [this, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => by ring
  rw [e]
  refine dvd_sum fun i _ => Dvd.dvd.mul_left ?_ _
  have := sub_dvd_pow_sub_pow (-z) y (p - 1 - i)
  have e2 : -z - y = -(y + z) := by ring
  rw [e2, neg_dvd] at this
  exact this

lemma prime_p_int (hp : p.Prime) : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp

/-- **Key factorization.** If `x^p + y^p + z^p = 0`, `y, z` coprime and `p ∤ x`, then
`y + z = a^p`, `Φ(y, z) = α^p` and `x = -(a α)`. -/
theorem key (hp : p.Prime) (hodd : Odd p) {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)
    (hyz : IsCoprime y z) (hpx : ¬ (p : ℤ) ∣ x) :
    ∃ a α : ℤ, y + z = a ^ p ∧ Φ p y z = α ^ p ∧ x = -(a * α) := by
  have hprod : (y + z) * Φ p y z = (-x) ^ p := by
    rw [Φ_mul hodd, hodd.neg_pow]; linarith
  have hcop : IsCoprime (y + z) (Φ p y z) := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨h1, -⟩
      have : (-x) ^ p = 0 := by rw [← hprod, h1, zero_mul]
      have hx : x = 0 := by
        have := pow_eq_zero_iff (n := p) (a := -x) hp.ne_zero |>.mp this
        linarith
      exact hpx (hx ▸ dvd_zero _)
    · intro r hr h1 h2
      have h3 : r ∣ (p : ℤ) * y ^ (p - 1) := by
        have := (Φ_sub_dvd (p := p) y z)
        have := (dvd_sub h2 (h1.trans this))
        simpa using this
      rcases hr.dvd_or_dvd h3 with hrp | hry
      · -- r ∣ p and r ∣ x
        have hrx : r ∣ x := by
          have : r ∣ (-x) ^ p := hprod ▸ h1.mul_right _
          have := hr.dvd_of_dvd_pow this
          simpa using this
        have hc : IsCoprime (p : ℤ) x :=
          (Irreducible.coprime_iff_not_dvd (prime_p_int hp).irreducible).mpr hpx
        exact hr.not_isUnit (hc.isUnit_of_dvd' hrp hrx)
      · have hry' := hr.dvd_of_dvd_pow hry
        have hrz : r ∣ z := by
          have := dvd_sub h1 hry'; simpa using this
        exact hr.not_isUnit (hyz.isUnit_of_dvd' hry' hrz)
  obtain ⟨a, ha⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop hodd hprod
  obtain ⟨α, hα⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop hodd hprod
  refine ⟨a, α, ha, hα, ?_⟩
  have : (a * α) ^ p = (-x) ^ p := by rw [mul_pow, ← ha, ← hα, hprod]
  have := (hodd.pow_inj).mp this
  linarith

section core

variable (hp : p.Prime) (hodd : Odd p) (hq : (2 * p + 1).Prime)
include hp hodd hq

/-- The case `q ∣ x` of the theorem. -/
theorem core {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hxz : IsCoprime x z)
    (hpx : ¬ (p : ℤ) ∣ x) (hpy : ¬ (p : ℤ) ∣ y) (hpz : ¬ (p : ℤ) ∣ z)
    (hqx : ((2 * p + 1 : ℕ) : ℤ) ∣ x) : False := by
  have hp2 := hp.two_le
  set q : ℕ := 2 * p + 1 with hqdef
  haveI := Fact.mk hq
  have hqnu : ¬ IsUnit (q : ℤ) := by
    rw [Int.isUnit_iff]; omega
  obtain ⟨a, α, ha, hα, hxa⟩ := key hp hodd h hyz hpx
  obtain ⟨b, -, hb, -, -⟩ : ∃ b β : ℤ, z + x = b ^ p ∧ Φ p z x = β ^ p ∧ y = -(b * β) :=
    key hp hodd (by linear_combination h) hxz.symm hpy
  obtain ⟨c, -, hc, -, -⟩ : ∃ c γ : ℤ, x + y = c ^ p ∧ Φ p x y = γ ^ p ∧ z = -(c * γ) :=
    key hp hodd (by linear_combination h) hxy hpz
  -- `b^p + c^p + (-a)^p = 2x ≡ 0 (mod q)`
  have hsum : (q : ℤ) ∣ b ^ p + c ^ p + (-a) ^ p := by
    rw [hodd.neg_pow, ← ha, ← hb, ← hc]
    have : z + x + (x + y) + -(y + z) = 2 * x := by ring
    rw [this]; exact hqx.mul_left 2
  rcases q_dvd_one hq hp2 hsum with hqb | hqc | hqa
  · -- `q ∣ z + x` and `q ∣ x`, so `q ∣ z`
    have : (q : ℤ) ∣ z + x := hb ▸ dvd_pow hqb hp.ne_zero
    have hqz : (q : ℤ) ∣ z := by have := dvd_sub this hqx; simpa using this
    exact hqnu (hxz.isUnit_of_dvd' hqx hqz)
  · have : (q : ℤ) ∣ x + y := hc ▸ dvd_pow hqc hp.ne_zero
    have hqy : (q : ℤ) ∣ y := by have := dvd_sub this hqx; simpa using this
    exact hqnu (hxy.isUnit_of_dvd' hqx hqy)
  · -- `q ∣ y + z`
    have hqa' : (q : ℤ) ∣ a := (dvd_neg).mp hqa
    have hyz0 : (q : ℤ) ∣ y + z := ha ▸ dvd_pow hqa' hp.ne_zero
    have hqy : ¬ (q : ℤ) ∣ y := fun hqy => hqnu (hxy.isUnit_of_dvd' hqx hqy)
    -- in `ZMod q`: `x = 0`, `z = -y`
    have ex : (x : ZMod q) = 0 := (intCast_eq_zero_iff q x).mpr hqx
    have ey : (y : ZMod q) ≠ 0 := fun e => hqy ((intCast_eq_zero_iff q y).mp e)
    have eyz : ((y + z : ℤ) : ZMod q) = 0 := (intCast_eq_zero_iff q _).mpr hyz0
    -- `y ≡ c^p ∈ {±1}` hence `y^(p-1) = 1`
    have eyc : (y : ZMod q) = (c : ZMod q) ^ p := by
      have := congrArg (fun t : ℤ => (t : ZMod q)) hc
      push_cast at this; rw [ex, zero_add] at this; exact this
    have hy1 : (y : ZMod q) ^ (p - 1) = 1 := by
      rcases pow_mod_trichotomy hq hp.pos (c : ZMod q) with e | e | e
      · exact absurd (eyc.trans e) ey
      · rw [eyc, e, one_pow]
      · rw [eyc, e]; exact (Nat.Odd.sub_odd hodd odd_one).neg_one_pow
    -- `Φ(y, z) ≡ p y^(p-1) = p (mod q)`
    have hΦ : (Φ p y z : ZMod q) = (p : ZMod q) := by
      obtain ⟨k, hk⟩ := Φ_sub_dvd (p := p) y z
      have := congrArg (fun t : ℤ => (t : ZMod q)) hk
      push_cast at this eyz
      rw [eyz, zero_mul, sub_eq_zero, hy1, mul_one] at this
      exact this
    -- `Φ = α^p ∈ {0, ±1}` mod `q`
    have hαp : (Φ p y z : ZMod q) = (α : ZMod q) ^ p := by rw [hα]; push_cast; rfl
    rcases pow_mod_trichotomy hq hp.pos (α : ZMod q) with e | e | e
    · -- `p ≡ 0`: impossible since `0 < p < q`
      rw [← hαp, hΦ, ZMod.natCast_eq_zero_iff] at e
      have := Nat.le_of_dvd hp.pos e; omega
    · rw [← hαp, hΦ] at e
      have : ((p - 1 : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_sub hp.one_le, e, Nat.cast_one, sub_self]
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by omega) this; omega
    · rw [← hαp, hΦ] at e
      have : ((p + 1 : ℕ) : ZMod q) = 0 := by
        push_cast; rw [e]; ring
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by omega) this; omega

/-- **Sophie Germain's theorem, pairwise coprime form.** -/
theorem sophieGermain_coprime {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hxz : IsCoprime x z) :
    (p : ℤ) ∣ x * y * z := by
  by_contra hpd
  have pp := prime_p_int hp
  have hpx : ¬ (p : ℤ) ∣ x := fun d => hpd ((d.mul_right y).mul_right z)
  have hpy : ¬ (p : ℤ) ∣ y := fun d => hpd ((d.mul_left x).mul_right z)
  have hpz : ¬ (p : ℤ) ∣ z := fun d => hpd (d.mul_left _)
  have hq0 : ((2 * p + 1 : ℕ) : ℤ) ∣ x ^ p + y ^ p + z ^ p := h ▸ dvd_zero _
  rcases q_dvd_one hq (hp.two_le) hq0 with hqx | hqy | hqz
  · exact core hp hodd hq h hxy hyz hxz hpx hpy hpz hqx
  · exact core hp hodd hq (x := y) (y := z) (z := x) (by linear_combination h)
      hyz hxz.symm hxy.symm hpy hpz hpx hqy
  · exact core hp hodd hq (x := z) (y := x) (z := y) (by linear_combination h)
      hxz.symm hxy hyz.symm hpz hpx hpy hqz

/-- **Sophie Germain's theorem.** Let `p` be an odd prime with `2p + 1` prime.  If
`x^p + y^p + z^p = 0` in integers, then `p ∣ x y z`. -/
theorem sophieGermain {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0) :
    (p : ℤ) ∣ x * y * z := by
  by_cases h0 : x = 0 ∧ y = 0
  · rw [h0.1]; simp
  -- divide by `d = gcd(x, y)`; then `d ∣ z`
  set d : ℤ := (Int.gcd x y : ℤ) with hd
  have hdpos : 0 < d := by
    rw [hd]; exact_mod_cast Int.gcd_pos_iff.mpr (by tauto)
  obtain ⟨x', hx'⟩ : d ∣ x := Int.gcd_dvd_left x y
  obtain ⟨y', hy'⟩ : d ∣ y := Int.gcd_dvd_right x y
  have hdz : d ∣ z := by
    have h1 : d ^ p ∣ z ^ p := by
      have : z ^ p = -(x ^ p + y ^ p) := by linarith
      rw [this, hx', hy', mul_pow, mul_pow]
      exact (Dvd.intro _ rfl |>.add (Dvd.intro _ rfl)).neg_right
    exact (Int.pow_dvd_pow_iff hp.ne_zero).mp h1
  obtain ⟨z', hz'⟩ := hdz
  have hd0 : d ≠ 0 := hdpos.ne'
  have h' : x' ^ p + y' ^ p + z' ^ p = 0 := by
    have : d ^ p * (x' ^ p + y' ^ p + z' ^ p) = 0 := by
      rw [← h, hx', hy', hz']; ring
    rcases mul_eq_zero.mp this with e | e
    · exact absurd (pow_eq_zero_iff hp.ne_zero |>.mp e) hd0
    · exact e
  have hxy' : IsCoprime x' y' := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := Int.gcd_div_gcd_div_gcd (i := x) (j := y) (Int.gcd_pos_iff.mpr (by tauto))
    have ex : x / d = x' := by rw [hx']; exact Int.mul_ediv_cancel_left _ hd0
    have ey : y / d = y' := by rw [hy']; exact Int.mul_ediv_cancel_left _ hd0
    rw [← hd, ex, ey] at this; exact this
  have cop_of : ∀ {u v w : ℤ}, u ^ p + v ^ p + w ^ p = 0 → IsCoprime u v → IsCoprime u w := by
    intro u v w e huv
    apply isCoprime_of_prime_dvd
    · rintro ⟨rfl, rfl⟩
      exact (not_isCoprime_zero_zero (R := ℤ)) (by
        have : v ^ p = 0 := by simpa [zero_pow hp.ne_zero] using e
        rw [pow_eq_zero_iff hp.ne_zero] at this; rwa [this] at huv)
    · intro r hr hu hw
      have : r ∣ v ^ p := by
        have : v ^ p = -(u ^ p + w ^ p) := by linarith
        rw [this]; exact ((dvd_pow hu hp.ne_zero).add (dvd_pow hw hp.ne_zero)).neg_right
      exact hr.not_isUnit (huv.isUnit_of_dvd' hu (hr.dvd_of_dvd_pow this))
  have hxz' : IsCoprime x' z' := cop_of h' hxy'
  have hyz' : IsCoprime y' z' := cop_of (u := y') (v := x') (w := z')
    (by linear_combination h') hxy'.symm
  have := sophieGermain_coprime hp hodd hq h' hxy' hyz' hxz'
  rw [hx', hy', hz']
  exact Dvd.dvd.mul_left this (d * d * d) |>.trans ⟨1, by ring⟩

/-- **First case of Fermat's Last Theorem for Sophie Germain primes.** -/
theorem flt_caseI_of_sophieGermain {a b c : ℕ} (h : a ^ p + b ^ p = c ^ p) :
    p ∣ a * b * c := by
  have hz : (a : ℤ) ^ p + (b : ℤ) ^ p + (-(c : ℤ)) ^ p = 0 := by
    rw [hodd.neg_pow]
    have : ((a ^ p + b ^ p : ℕ) : ℤ) = ((c ^ p : ℕ) : ℤ) := by rw [h]
    push_cast at this; linarith
  have := sophieGermain hp hodd hq hz
  have : (p : ℤ) ∣ ((a * b * c : ℕ) : ℤ) := by
    push_cast; rw [show (a : ℤ) * b * c = -((a : ℤ) * b * -(c : ℤ)) by ring]
    exact this.neg_right
  exact_mod_cast this

end core

theorem flt_caseI_five {a b c : ℕ} (h : a ^ 5 + b ^ 5 = c ^ 5) : 5 ∣ a * b * c :=
  flt_caseI_of_sophieGermain (p := 5) (by norm_num) (by decide) (by norm_num) h
theorem flt_caseI_eleven {a b c : ℕ} (h : a ^ 11 + b ^ 11 = c ^ 11) : 11 ∣ a * b * c :=
  flt_caseI_of_sophieGermain (p := 11) (by norm_num) (by decide) (by norm_num) h
theorem flt_caseI_23 {a b c : ℕ} (h : a ^ 23 + b ^ 23 = c ^ 23) : 23 ∣ a * b * c :=
  flt_caseI_of_sophieGermain (p := 23) (by norm_num) (by decide) (by norm_num) h
theorem flt_caseI_29 {a b c : ℕ} (h : a ^ 29 + b ^ 29 = c ^ 29) : 29 ∣ a * b * c :=
  flt_caseI_of_sophieGermain (p := 29) (by norm_num) (by decide) (by norm_num) h
theorem flt_caseI_41 {a b c : ℕ} (h : a ^ 41 + b ^ 41 = c ^ 41) : 41 ∣ a * b * c :=
  flt_caseI_of_sophieGermain (p := 41) (by norm_num) (by decide) (by norm_num) h
theorem flt_caseI_53 {a b c : ℕ} (h : a ^ 53 + b ^ 53 = c ^ 53) : 53 ∣ a * b * c :=
  flt_caseI_of_sophieGermain (p := 53) (by norm_num) (by decide) (by norm_num) h
theorem flt_caseI_83 {a b c : ℕ} (h : a ^ 83 + b ^ 83 = c ^ 83) : 83 ∣ a * b * c :=
  flt_caseI_of_sophieGermain (p := 83) (by norm_num) (by decide) (by norm_num) h
theorem flt_caseI_89 {a b c : ℕ} (h : a ^ 89 + b ^ 89 = c ^ 89) : 89 ∣ a * b * c :=
  flt_caseI_of_sophieGermain (p := 89) (by norm_num) (by decide) (by norm_num) h

end APEX.ClassicAudit.SophieGermain
