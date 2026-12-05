import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Crystallographic restriction in every dimension (APEX-TOP-2)

**Status: KNOWN_RESULT (classical; sharp form: Hiller, *Amer. Math. Monthly* 1985), formalized here.**

For a matrix `A ∈ M_n(ℚ)` of finite order (in particular any element of `GL(n, ℤ)` of finite
order, i.e. any holonomy element of a flat `n`-manifold or point-group element of an
`n`-dimensional crystal), the minimal polynomial is a product of *distinct* cyclotomic polynomials
`Φ_d`, `d ∈ S`, whose degrees `φ(d)` add up to at most `n`; hence `A ^ lcm(S) = 1`.

## Main results
* `minpoly_eq_prod_cyclotomic`-style core `finite_order_cyclotomic`:
  `A ^ N = 1`, `N ≥ 1` ⇒ `∃ S ⊆ divisors N, Σ_{d∈S} φ(d) ≤ n ∧ A ^ (lcm S) = 1`.
* `totient_le_three`: `0 < d`, `φ d ≤ 3` ⇒ `d ∈ {1,2,3,4,6}`.
* `crystallographic_restriction_three`: for `A ∈ M₃(ℚ)` (`n ≤ 3` works too) of finite order,
  `A ^ 4 = 1 ∨ A ^ 6 = 1`; `crystallographic_restriction_three_int` for `M₃(ℤ)`.
  This is the statement used in the classification of the ten closed flat 3-manifolds
  (holonomy groups of `E1 … E10` have element orders in `{1,2,3,4,6}`).

The full classification (Bieberbach groups in dimension 3) is **not** formalized.
-/

namespace APEX.Topology.CrystallographicGeneral

open Polynomial Finset

theorem aeval_eq_zero_of_minpoly_dvd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) {p : ℚ[X]}
    (h : minpoly ℚ A ∣ p) : aeval A p = 0 := by
  obtain ⟨q, rfl⟩ := h
  simp [map_mul, minpoly.aeval]

/-- **General crystallographic restriction.** -/
theorem finite_order_cyclotomic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (N : ℕ) (hN : 0 < N)
    (h : A ^ N = 1) :
    ∃ S : Finset ℕ, S ⊆ N.divisors ∧ (∑ d ∈ S, d.totient) ≤ n ∧ A ^ (S.lcm id) = 1 := by
  classical
  set μ := minpoly ℚ A with hμdef
  have hμN : μ ∣ X ^ N - 1 := minpoly.dvd ℚ A (by simp [h])
  set S := N.divisors.filter (fun d => cyclotomic d ℚ ∣ μ) with hS
  refine ⟨S, filter_subset _ _, ?_, ?_⟩
  · -- degree count
    have hPμ : (∏ d ∈ S, cyclotomic d ℚ) ∣ μ := by
      refine Finset.prod_dvd_of_coprime ?_ (fun d hd => (mem_filter.mp hd).2)
      intro a _ b _ hab
      exact cyclotomic.isCoprime_rat hab
    have hμ0 : μ ≠ 0 := minpoly.ne_zero (Matrix.isIntegral A)
    have h1 := natDegree_le_of_dvd hPμ hμ0
    have h2 : μ.natDegree ≤ n := by
      have := natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A) (Matrix.charpoly_monic A).ne_zero
      simpa using this
    rw [natDegree_prod_of_monic _ _ (fun d _ => cyclotomic.monic d ℚ)] at h1
    simp only [natDegree_cyclotomic] at h1
    omega
  · -- μ divides ∏_{d∈S} Φ_d, which divides X^m − 1
    have hμP : μ ∣ ∏ d ∈ S, cyclotomic d ℚ := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one hN,
        ← Finset.prod_filter_mul_prod_filter_not N.divisors (fun d => cyclotomic d ℚ ∣ μ)] at hμN
      refine IsCoprime.dvd_of_dvd_mul_right ?_ hμN
      refine IsCoprime.prod_right fun d hd => ?_
      have hd' := (mem_filter.mp hd)
      have hpos : 0 < d := Nat.pos_of_mem_divisors hd'.1
      exact ((cyclotomic.irreducible_rat hpos).coprime_iff_not_dvd.mpr hd'.2).symm
    have hm0 : S.lcm id ≠ 0 := by
      rw [Ne, Finset.lcm_eq_zero_iff]
      rintro ⟨x, hx, hx0⟩
      have := Nat.pos_of_mem_divisors (mem_filter.mp hx).1
      simp at hx0; omega
    have hPm : (∏ d ∈ S, cyclotomic d ℚ) ∣ X ^ (S.lcm id) - 1 := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one (Nat.pos_of_ne_zero hm0)]
      refine Finset.prod_dvd_prod_of_subset _ _ _ (fun d hd => ?_)
      rw [Nat.mem_divisors]
      exact ⟨Finset.dvd_lcm (f := id) hd, hm0⟩
    have := aeval_eq_zero_of_minpoly_dvd A (hμP.trans hPm)
    simpa [sub_eq_zero] using this

theorem totient_le_three {d : ℕ} (hd : 0 < d) (h : d.totient ≤ 3) :
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 := by
  have htd : 0 < d.totient := Nat.totient_pos.mpr hd
  have key : ∀ x, x ∣ d → x.totient ≤ 3 := fun x hx =>
    (Nat.le_of_dvd htd (Nat.totient_dvd_of_dvd hx)).trans h
  obtain ⟨a, m, hm2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 2 (by norm_num)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm2
  obtain ⟨b, r, hr3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by norm_num)
  have hr1 : r = 1 := by
    by_contra hr
    obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr
    have hp2 : p ≠ 2 := by rintro rfl; exact hm2 (hpr.trans (Dvd.intro_left _ rfl))
    have hp3 : p ≠ 3 := by rintro rfl; exact hr3 hpr
    have := key p (hpr.trans (Dvd.intro_left _ rfl) |>.trans (Dvd.intro_left _ rfl))
    rw [Nat.totient_prime hp] at this
    have h2 := hp.two_le
    have hp4 : p ≤ 4 := by omega
    interval_cases p
    · exact hp2 rfl
    · exact hp3 rfl
    · exact absurd hp (by decide)
  subst hr1
  have ha : a ≤ 2 := by
    by_contra ha
    have h8 : 2 ^ 3 ∣ 2 ^ a * (3 ^ b * 1) :=
      (pow_dvd_pow 2 (by omega)).trans (Dvd.intro _ rfl)
    have := key _ h8
    rw [show Nat.totient (2 ^ 3) = 4 by decide] at this
    omega
  have hb : b ≤ 1 := by
    by_contra hb
    have h9 : 3 ^ 2 ∣ 2 ^ a * (3 ^ b * 1) :=
      ((pow_dvd_pow 3 (by omega)).trans (Dvd.intro _ rfl)).trans (Dvd.intro_left _ rfl)
    have := key _ h9
    rw [show Nat.totient (3 ^ 2) = 6 by decide] at this
    omega
  clear key htd hd hm0 hm2 hr3
  interval_cases a <;> interval_cases b <;> norm_num at h ⊢
  rw [show Nat.totient 12 = 4 by decide] at h
  omega

/-- **Crystallographic restriction in dimension ≤ 3.** -/
theorem crystallographic_restriction_three {n : ℕ} (hn : n ≤ 3) (A : Matrix (Fin n) (Fin n) ℚ)
    (N : ℕ) (hN : 0 < N) (h : A ^ N = 1) : A ^ 4 = 1 ∨ A ^ 6 = 1 := by
  classical
  obtain ⟨S, hSN, hsum, hA⟩ := finite_order_cyclotomic A N hN h
  have hpos : ∀ d ∈ S, 0 < d := fun d hd => Nat.pos_of_mem_divisors (hSN hd)
  have hsmall : ∀ d ∈ S, d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 := fun d hd =>
    totient_le_three (hpos d hd)
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hd).trans (hsum.trans hn))
  have pair : ∀ a b, a ∈ S → b ∈ S → a ≠ b → a.totient + b.totient ≤ 3 := by
    intro a b ha hb hab
    have := Finset.sum_le_sum_of_subset (f := Nat.totient) (Finset.insert_subset ha
      (Finset.singleton_subset_iff.mpr hb))
    rw [Finset.sum_pair hab] at this
    omega
  have hpow : ∀ k, S.lcm id ∣ k → A ^ k = 1 := by
    rintro k ⟨c, rfl⟩; rw [pow_mul, hA, one_pow]
  by_cases h4 : 4 ∈ S
  · left
    refine hpow 4 (Finset.lcm_dvd fun d hd => ?_)
    rcases hsmall d hd with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · have := pair 4 3 h4 hd (by norm_num); simp [Nat.totient_prime Nat.prime_three] at this
      norm_num [show Nat.totient 4 = 2 by decide] at this
    · simp
    · have := pair 4 6 h4 hd (by norm_num)
      norm_num [show Nat.totient 4 = 2 by decide, show Nat.totient 6 = 2 by decide] at this
  · right
    refine hpow 6 (Finset.lcm_dvd fun d hd => ?_)
    rcases hsmall d hd with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact absurd hd h4
    · simp

/-- Integer version: every finite-order element of `GL(3, ℤ)` (e.g. the holonomy of a closed flat
3-manifold) has order `1, 2, 3, 4` or `6`. -/
theorem crystallographic_restriction_three_int (A : Matrix (Fin 3) (Fin 3) ℤ) (N : ℕ) (hN : 0 < N)
    (h : A ^ N = 1) : A ^ 4 = 1 ∨ A ^ 6 = 1 := by
  set f := (Int.castRingHom ℚ).mapMatrix (m := Fin 3)
  have hinj : Function.Injective f := Matrix.map_injective Int.cast_injective
  have hf : f A ^ N = 1 := by rw [← map_pow, h, map_one]
  rcases crystallographic_restriction_three le_rfl (f A) N hN hf with h' | h'
  · left; apply hinj; rw [map_pow, h', map_one]
  · right; apply hinj; rw [map_pow, h', map_one]

end APEX.Topology.CrystallographicGeneral
