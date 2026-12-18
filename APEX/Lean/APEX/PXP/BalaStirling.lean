import APEX.PXP.HannaSqrt

/-!
# APEX-PXP-20: Bala's periodicity conjecture for e.g.f.s of the form `G(e^x - 1)`

P. Bala (OEIS A354242, A354253, July 2022) conjectured: if `G(y) = ∑ g_j y^j` has integer
coefficients and `a(n) = n! [x^n] G(e^x - 1)`, then for every `k ≥ 1` the sequence
`a(n) mod k` is eventually periodic with period dividing `φ(k)`.  Examples:
A354242 (`1/√(5 - 4e^x)`, `g_j = C(2j,j)`), A354253 (`1/√(9 - 8e^x)`, `g_j = 2^j C(2j,j)`).

We prove the conjecture: `a(n + φ k) ≡ a(n) (mod k)` for all `n ≥ k`.

Setting (Hurwitz ring over `ℤ`, no factorial division):
* `u = e^x - 1` is the sequence `(0,1,1,1,…)`;
* `hpow u j` is the coefficient sequence of `(e^x-1)^j`;
* `a G n = ∑_{j ≤ n} G j · (hpow u j) n` is the e.g.f. coefficient of `G(e^x - 1)`
  (terms `j > n` vanish, `upow_eq_zero_of_lt`).

Proof: (i) `hpow u j = j! · D j` with an integer sequence `D j` (divided powers; `D j n` is the
Stirling number `S(n,j)`), so the terms `j ≥ k` vanish mod `k`; (ii) binomial theorem
`(e^x-1)^j = ∑_i C(j,i)(-1)^{j-i} e^{ix}`; (iii) `i^(n+φ k) ≡ i^n (mod k)` for `n ≥ k`, for every
integer `i` (Euler on prime powers coprime to `i`, nilpotence on the others).
-/

namespace APEX.PXP.BalaStirling

open Finset
open scoped BigOperators Nat
open APEX.PXP.HurwitzPeriodicity
open APEX.PXP.DescentSignature
open APEX.PXP.DescentSignature.Hur
open APEX.PXP.HannaSqrt (E E_mul E_zero)

/-- `e^x - 1`. -/
def u : ℕ → ℤ := fun n => if n = 0 then 0 else 1

/-- E.g.f. coefficients of `G(e^x - 1)`. -/
def a (G : ℕ → ℤ) (n : ℕ) : ℤ := ∑ j ∈ range (n + 1), G j * hpow u j n

/-! ## Divided powers -/

/-- `D j n = S(n,j)`, defined by `D (j+1) (n+1) = ∑_k C(n,k) D j k`. -/
def D : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | _ + 1, 0 => 0
  | j + 1, n + 1 => ∑ k ∈ range (n + 1), (n.choose k : ℤ) * D j k

theorem D_eq_zero_of_lt : ∀ j n, n < j → D j n = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | j + 1, n + 1, h => by
    simp only [D]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [D_eq_zero_of_lt j k (by have := Finset.mem_range.mp hk; omega), mul_zero]

theorem shift_u : shift u = fun _ => (1 : ℤ) := by
  funext n; simp [shift, u]

theorem hpow_u_zero (j : ℕ) (hj : 0 < j) : hpow u j 0 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp [hpow, u]

/-- Divided powers: `(e^x-1)^j = j! · D j`. -/
theorem hpow_u_eq (j : ℕ) : hpow u j = fun n => (j.factorial : ℤ) * D j n := by
  induction j with
  | zero => funext n; simp [hpow, hunit, D]
  | succ j ih =>
    funext n
    cases n with
    | zero => rw [hpow_u_zero _ (Nat.succ_pos j)]; simp [D]
    | succ n =>
      have hs := congrFun (shift_hpow u j) n
      simp only [shift] at hs
      rw [hs, ih, shift_u]
      simp only [Pi.smul_apply, smul_eq_mul, D]
      rw [hmul_choose, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast [Nat.factorial_succ]
      ring

theorem upow_eq_zero_of_lt {j n : ℕ} (h : n < j) : hpow u j n = 0 := by
  rw [hpow_u_eq]; simp only [D_eq_zero_of_lt j n h, mul_zero]

theorem factorial_dvd_upow (j n : ℕ) : (j.factorial : ℤ) ∣ hpow u j n := by
  rw [hpow_u_eq]; exact dvd_mul_right _ _

/-! ## Binomial expansion `(e^x - 1)^j = ∑ C(j,i) (-1)^{j-i} e^{ix}` -/

theorem intCast_hur (z : ℤ) : (z : Hur ℤ) = z • (1 : Hur ℤ) := by
  rw [zsmul_eq_mul, mul_one]

theorem mul_zsmul_one_apply (X : Hur ℤ) (z : ℤ) (n : ℕ) :
    (X * (z • (1 : Hur ℤ))) n = X n * z := by
  rw [mul_smul_comm, mul_one]
  change z • X n = X n * z
  rw [smul_eq_mul, mul_comm]

theorem E_one_pow (i : ℕ) : (E (1 : ℤ)) ^ i = E (i : ℤ) := by
  induction i with
  | zero => rw [pow_zero, Nat.cast_zero, E_zero]
  | succ i ih => rw [pow_succ, ih, E_mul]; push_cast; rfl

theorem u_eq : (ofSeq u : Hur ℤ) = E 1 + (-1) := by
  funext n
  simp only [Hur.add_apply, Hur.neg_apply, Hur.one_apply]
  simp only [E, ofSeq, one_pow, u]
  split <;> simp

theorem upow_formula (j n : ℕ) :
    hpow u j n = ∑ i ∈ range (j + 1), (j.choose i : ℤ) * (-1) ^ (j - i) * (i : ℤ) ^ n := by
  have h : (ofSeq u : Hur ℤ) ^ j = ∑ i ∈ range (j + 1),
      E (1 : ℤ) ^ i * (-1) ^ (j - i) * (j.choose i : Hur ℤ) := by
    rw [u_eq, add_pow]
  have h2 := congrFun h n
  rw [pow_eq_hpow] at h2
  change hpow u j n = _ at h2
  rw [h2, Hur.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : ((-1 : Hur ℤ)) ^ (j - i) * (j.choose i : Hur ℤ) =
      (((-1) ^ (j - i) * (j.choose i : ℤ) : ℤ) : Hur ℤ) := by push_cast; rfl
  rw [mul_assoc, hc, intCast_hur, mul_zsmul_one_apply, E_one_pow]
  simp only [E, ofSeq]
  ring

/-! ## Powers modulo `k` are eventually `φ(k)`-periodic -/

theorem pow_add_totient_modEq (i k n : ℕ) (hk : 0 < k) (hn : k ≤ n) :
    i ^ (n + φ k) ≡ i ^ n [MOD k] := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : n ≠ 0 := by omega
    simp only [zero_pow this, zero_pow (by omega : n + φ k ≠ 0)]
    exact Nat.ModEq.refl 0
  have hle : i ^ n ≤ i ^ (n + φ k) := Nat.pow_le_pow_right hi (by omega)
  refine Nat.ModEq.symm ((Nat.modEq_iff_dvd' hle).mpr ?_)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  by_cases hpi : p ∣ i
  · -- `p^e ∣ i^n` because `e ≤ k ≤ n`
    have he : e ≤ n := by
      have h1 : p ^ e ≤ k := Nat.le_of_dvd hk hpe
      have h2 : e < p ^ e := Nat.lt_pow_self hp.one_lt
      omega
    have hdiv : p ^ e ∣ i ^ n := (Nat.pow_dvd_pow p he).trans (pow_dvd_pow_of_dvd hpi n)
    have hdiv2 : p ^ e ∣ i ^ (n + φ k) := by rw [pow_add]; exact hdiv.mul_right _
    exact Nat.dvd_sub hdiv2 hdiv
  · have hcop : Nat.Coprime i (p ^ e) :=
      Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpi).symm
    have h1 := Nat.ModEq.pow_totient hcop
    obtain ⟨c, hc⟩ := Nat.totient_dvd_of_dvd hpe
    have h2 : i ^ φ k ≡ 1 [MOD p ^ e] := by
      rw [hc, pow_mul]; simpa using h1.pow c
    have h3 : i ^ n ≡ i ^ (n + φ k) [MOD p ^ e] := by
      rw [pow_add]; simpa using (Nat.ModEq.refl (i ^ n)).mul h2.symm
    exact (Nat.modEq_iff_dvd' hle).mp h3

theorem zpow_add_totient (i : ℕ) (k n : ℕ) (hk : 0 < k) (hn : k ≤ n) :
    ((i : ZMod k)) ^ (n + φ k) = (i : ZMod k) ^ n := by
  have := (ZMod.natCast_eq_natCast_iff _ _ k).mpr (pow_add_totient_modEq i k n hk hn)
  push_cast at this
  exact this

/-! ## Main theorem -/

/-- Modulo `k`, only the terms `j < k` survive. -/
theorem a_mod (G : ℕ → ℤ) (k : ℕ) (hk : 0 < k) (n : ℕ) :
    (a G n : ZMod k) = ∑ j ∈ range k, (G j : ZMod k) * ((hpow u j n : ℤ) : ZMod k) := by
  have hext : a G n = ∑ j ∈ range (n + 1 + k), G j * hpow u j n := by
    unfold a
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j hj hj' => ?_
    rw [upow_eq_zero_of_lt (by simp at hj'; omega), mul_zero]
  have hsplit : ∑ j ∈ range (n + 1 + k), G j * hpow u j n =
      ∑ j ∈ range k, G j * hpow u j n + ∑ j ∈ Ico k (n + 1 + k), G j * hpow u j n := by
    rw [Finset.sum_range_add_sum_Ico _ (by omega)]
  rw [hext, hsplit]
  push_cast
  have hz : ∑ j ∈ Ico k (n + 1 + k), (G j : ZMod k) * ((hpow u j n : ℤ) : ZMod k) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : k ≤ j := (Finset.mem_Ico.mp hj).1
    have hd : (k : ℤ) ∣ hpow u j n :=
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hk hjk)).trans (factorial_dvd_upow j n)
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mpr hd, mul_zero]
  rw [hz, add_zero]

theorem upow_mod_periodic (j k n : ℕ) (hk : 0 < k) (hn : k ≤ n) :
    ((hpow u j (n + φ k) : ℤ) : ZMod k) = ((hpow u j n : ℤ) : ZMod k) := by
  rw [upow_formula, upow_formula]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zpow_add_totient i k n hk hn]

/-- **Bala's conjecture (A354242, A354253, 2022).** For integer `G`, the e.g.f. coefficients of
`G(e^x - 1)` satisfy `a(n + φ k) ≡ a(n) (mod k)` for all `n ≥ k`. -/
theorem bala_periodic (G : ℕ → ℤ) (k : ℕ) (hk : 0 < k) (n : ℕ) (hn : k ≤ n) :
    (a G (n + φ k) : ZMod k) = (a G n : ZMod k) := by
  rw [a_mod G k hk, a_mod G k hk]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [upow_mod_periodic j k n hk hn]

theorem bala_periodic_int (G : ℕ → ℤ) (k : ℕ) (hk : 0 < k) (n : ℕ) (hn : k ≤ n) :
    a G (n + φ k) ≡ a G n [ZMOD k] :=
  (ZMod.intCast_eq_intCast_iff _ _ k).mp (bala_periodic G k hk n hn)

/-- A354242: e.g.f. `1/√(5 - 4e^x) = ∑ C(2j,j) (e^x-1)^j`. -/
def A354242 : ℕ → ℤ := a fun j => ((2 * j).choose j : ℤ)

/-- A354253: e.g.f. `1/√(9 - 8e^x) = ∑ 2^j C(2j,j) (e^x-1)^j`. -/
def A354253 : ℕ → ℤ := a fun j => 2 ^ j * ((2 * j).choose j : ℤ)

theorem A354242_periodic (k : ℕ) (hk : 0 < k) (n : ℕ) (hn : k ≤ n) :
    A354242 (n + φ k) ≡ A354242 n [ZMOD k] := bala_periodic_int _ k hk n hn

theorem A354253_periodic (k : ℕ) (hk : 0 < k) (n : ℕ) (hn : k ≤ n) :
    A354253 (n + φ k) ≡ A354253 n [ZMOD k] := bala_periodic_int _ k hk n hn

#print axioms hpow_u_eq
#print axioms upow_formula
#print axioms pow_add_totient_modEq
#print axioms bala_periodic
#print axioms A354242_periodic
#print axioms A354253_periodic

end APEX.PXP.BalaStirling
