import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Audit of the Fermat preprints (Preece–Batenin, Zenodo 10.5281/zenodo.14787672, 2025-02-01,
# and 10.5281/zenodo.15343050, 2025-05-05)

The preprints argue from Zeckendorf's theorem, Binet's formula and the irrationality of the
golden ratio `φ` that the "irrational components" of `x^n + y^n` and `z^n` cannot cancel, hence
`x^n + y^n = z^n` has no positive integer solutions.  Fermat's Last Theorem is true
(Wiles 1995, Taylor–Wiles 1995); its full Lean formalization is the ongoing Imperial College
project (Buzzard).  Mathlib currently proves the exponents 3 and 4.

Proved here:
* `flt_three`, `flt_four`, `flt_of_three_or_four_dvd`: FLT for every exponent divisible by 3 or 4
  (Euler, Fermat; Mathlib).
* `flt_iff_primes_ge_five`: `FermatLastTheorem ↔ ∀ p prime, p ≥ 5 → FermatLastTheoremFor p`.
* Preprint 2025-02-01, §3 (exact failing step): "`F_k^m = ((φ^k − (1−φ)^k)/√5)^m` keeps an
  irreducible irrational component".  False: `binet_power_is_natural` (it is the natural number
  `F_k^m`), `zeckendorf_power_is_integer` (`F₃⁴ = 2⁴ = 16`).  Supporting facts:
  `integer_phi_coordinate` (integers have zero `φ`-coordinate, so both sides of
  `x^n + y^n = z^n` have zero irrational part) and `binet_cancellation` (`φ^k`, `ψ^k` are
  irrational yet their Binet combination is an integer).
* `fibonacci_argument_proves_too_much`: the Fibonacci/Zeckendorf data are the same for `n = 2`,
  where `3² + 4² = 5²`; `F_{2k+1} = F_{k+1}² + F_k²` (`fib_sum_two_squares`).
* Preprint 2025-05-05, §2.1 (exact failing step): from `x^n + y^n = z^n` it derives
  `N(x) + N(y) = N(z)` with `N = log_φ`, i.e. treats the log of a sum as a sum of logs.
  `fractalLevel_add_iff`: that condition means `x·y = z`; `fractal_level_step_fails`: the
  paper's own example `3² + 4² = 5²` violates it.  §5.2.3/5.2.5 ("factors in `ℤ[ζ_n]` are
  non-integer"): `cyclotomic_factor_integral` shows `x + ζ^j y` is an algebraic integer.
-/

namespace APEX.ClassicAudit.Fermat

open Real

theorem flt_three : FermatLastTheoremFor 3 := fermatLastTheoremThree

theorem flt_four : FermatLastTheoremFor 4 := fermatLastTheoremFour

/-- FLT for every exponent divisible by 3 or by 4. -/
theorem flt_of_three_or_four_dvd {n : ℕ} (h : 3 ∣ n ∨ 4 ∣ n) : FermatLastTheoremFor n := by
  rcases h with h | h
  · exact flt_three.mono h
  · exact flt_four.mono h

/-- What remains of FLT after Mathlib's cases `n = 3, 4`: the primes `p ≥ 5`. -/
theorem flt_iff_primes_ge_five :
    FermatLastTheorem ↔ ∀ p : ℕ, p.Prime → 5 ≤ p → FermatLastTheoremFor p := by
  constructor
  · intro h p _ hp; exact h p (by omega)
  · intro h
    apply FermatLastTheorem.of_odd_primes
    intro p hp hodd
    by_cases h3 : p = 3
    · subst h3; exact flt_three
    · apply h p hp
      have h2 := hp.two_le
      have : p ≠ 2 := by
        rintro rfl; exact (by decide : ¬ Odd 2) hodd
      have : p ≠ 4 := by
        rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
      omega

/-- **Gap 1.** Integers have zero `φ`-coordinate: `a + bφ = c` with `a b c ∈ ℤ` forces `b = 0`. -/
theorem integer_phi_coordinate {a b c : ℤ} (h : (a : ℝ) + b * goldenRatio = c) : b = 0 := by
  by_contra hb
  have hirr := (goldenRatio_irrational.intCast_mul hb).intCast_add a
  apply hirr
  exact ⟨(c : ℚ), by push_cast; rw [h]⟩

/-- `φ^(k+1) = F_{k+1} φ + F_k`. -/
lemma goldenRatio_pow_succ_eq (k : ℕ) :
    goldenRatio ^ (k + 1) = (Nat.fib (k + 1) : ℝ) * goldenRatio + Nat.fib k := by
  rw [← goldenRatio_mul_fib_succ_add_fib]; ring

lemma goldenConj_pow_succ_eq (k : ℕ) :
    goldenConj ^ (k + 1) = (Nat.fib (k + 1) : ℝ) * goldenConj + Nat.fib k := by
  rw [← goldenConj_mul_fib_succ_add_fib]; ring

/-- **Gap 2.** Irrational components cancel in every Binet formula. -/
theorem binet_cancellation (k : ℕ) (hk : 1 ≤ k) :
    Irrational (goldenRatio ^ k) ∧ Irrational (goldenConj ^ k) ∧
      (goldenRatio ^ k - goldenConj ^ k) / √5 = Nat.fib k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hF : (Nat.fib (j + 1) : ℤ) ≠ 0 := by
    have := Nat.fib_pos.mpr (Nat.succ_pos j)
    exact_mod_cast this.ne'
  refine ⟨?_, ?_, (coe_fib_eq _).symm⟩
  · rw [goldenRatio_pow_succ_eq]
    have := (goldenRatio_irrational.intCast_mul hF).intCast_add (Nat.fib j : ℤ)
    simpa [add_comm] using this
  · rw [goldenConj_pow_succ_eq]
    have := (goldenConj_irrational.intCast_mul hF).intCast_add (Nat.fib j : ℤ)
    simpa [add_comm] using this

/-- `F_{2k+1} = F_{k+1}² + F_k²`: sums of two Fibonacci squares are Fibonacci numbers. -/
theorem fib_sum_two_squares (k : ℕ) : Nat.fib (k + 1) ^ 2 + Nat.fib k ^ 2 = Nat.fib (2 * k + 1) :=
  (Nat.fib_two_mul_add_one k).symm

/-- **Gap 3.** The Fibonacci/Zeckendorf data of the argument are equally present for `n = 2`,
where Fermat's equation has solutions. -/
theorem fibonacci_argument_proves_too_much :
    ¬ FermatLastTheoremFor 2 ∧ 3 ^ 2 + 4 ^ 2 = 5 ^ 2 ∧
      Nat.zeckendorf 3 = [4] ∧ Nat.zeckendorf 4 = [4, 2] ∧ Nat.zeckendorf 5 = [5] ∧
      Nat.fib 4 = 3 ∧ Nat.fib 4 + Nat.fib 2 = 4 ∧ Nat.fib 5 = 5 := by
  refine ⟨not_fermatLastTheoremFor_two, by norm_num, ?_, ?_, ?_, by decide, by decide, by decide⟩
  all_goals simp [Nat.zeckendorf, Nat.greatestFib, Nat.findGreatest, Nat.fib_add_two]


/-- **Gap 2′ (the exact failing step of the 2025-02-01 preprint, §3).**  The preprint asserts
that `F_k^m = ((φ^k − (1−φ)^k)/√5)^m` keeps an "irrational component" and cannot be rational.
In fact it is the natural number `F_k^m`. -/
theorem binet_power_is_natural (k m : ℕ) :
    ((goldenRatio ^ k - (1 - goldenRatio) ^ k) / √5) ^ m = ((Nat.fib k ^ m : ℕ) : ℝ) := by
  rw [one_sub_goldenConj, ← coe_fib_eq]; push_cast; ring

/-- The §4 argument ("`x^n` contains irreducible irrational residues, so it cannot be an
integer") would forbid `x^n ∈ ℕ` for every Zeckendorf-represented `x`, already false for
`x = 2 = F₃`: `2^4 = 16`. -/
theorem zeckendorf_power_is_integer : Nat.fib 3 ^ 4 = 16 ∧
    ((goldenRatio ^ 3 - goldenConj ^ 3) / √5) ^ 4 = 16 := by
  refine ⟨by decide, ?_⟩
  rw [← coe_fib_eq]; norm_num [show Nat.fib 3 = 2 by decide]

/-- Fractal level `N(X) = log X / log φ` of the 2025-05-05 preprint. -/
noncomputable def fractalLevel (X : ℝ) : ℝ := Real.log X / Real.log goldenRatio

/-- `N(x) + N(y) = N(z)` is just `x·y = z` (for positive reals). -/
theorem fractalLevel_add_iff {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    fractalLevel x + fractalLevel y = fractalLevel z ↔ x * y = z := by
  have hl : 0 < Real.log goldenRatio := Real.log_pos one_lt_goldenRatio
  unfold fractalLevel
  rw [← add_div, div_left_inj₀ hl.ne', ← Real.log_mul hx.ne' hy.ne']
  constructor
  · intro h; exact Real.log_injOn_pos (Set.mem_Ioi.mpr (mul_pos hx hy)) (Set.mem_Ioi.mpr hz) h
  · intro h; rw [h]

/-- **The exact failing step of the 2025-05-05 preprint, §2.1.**  From `x^n + y^n = z^n` it
"takes `log_φ` of both sides" and obtains `N(x) + N(y) = N(z)`, i.e. `log` of a sum treated as
a sum of logs.  Already the paper's own example `3² + 4² = 5²` violates the derived condition. -/
theorem fractal_level_step_fails :
    (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 ∧ fractalLevel 3 + fractalLevel 4 ≠ fractalLevel 5 := by
  refine ⟨by norm_num, ?_⟩
  rw [Ne, fractalLevel_add_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- §5.2.3/5.2.5 claim that the factors `x + ζ y` in `ℤ[ζ_n]` are "non-integer".  They are
algebraic integers. -/
theorem cyclotomic_factor_integral {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (x y : ℤ) (j : ℕ) : IsIntegral ℤ ((x : ℂ) + ζ ^ j * y) := by
  have hz : IsIntegral ℤ ζ := hζ.isIntegral hn
  exact (isIntegral_algebraMap (x := x)).add ((hz.pow j).mul isIntegral_algebraMap)

end APEX.ClassicAudit.Fermat
