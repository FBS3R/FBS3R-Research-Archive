/-
# Bala's congruences for 2-up-2-down permutations (OEIS A131454), and the PXP link

OEIS A131454 lists `a(n)`, the number of 2-up, 2-down, …, 2-up permutations of length `4n + 3`,
with e.g.f. `∑ a(n) x^(4n+3)/(4n+3)! = (sinh x - sin x)/(1 + cos x cosh x)`. In 2007 P. Bala
noted that the listed terms suggest

  `a(n) ≡ 1 (mod 10)`, `a(n) ≡ 1 + 70 n (mod 100)`, `a(n) ≡ 1 + 70 n + 200 n (n - 1) (mod 1000)`,

and asked: "Are these congruences true for all n?"

## Proved here (no `sorry`, standard axioms only)
* `coeff_udNum`: `sinh x - sin x = ∑_j 2 x^(4j+3)/(4j+3)!`.
* `ud_rec`: the e.g.f. coefficients `u n = (4n+3)! [x^(4n+3)] (sinh - sin)/(1 + cos cosh)` satisfy
  `2 u n + ∑_{k<n} C(4n+3, 4k+3) (-4)^(n-k) u k = 2`.
* `bala_mod_1000` (**answer to the OEIS question, yes**): for every `n`, `u n` is an integer
  `z` with `z ≡ 1 + 70 n + 200 n (n - 1) [ZMOD 1000]`; `bala_mod_100`, `bala_mod_10` follow.
* `chainCount_eq` (**PXP link**): the PXP top coefficients `c_m = chainCount m` satisfy
  `c_(m+1) = (2m+2) · (2m+1)! [x^(2m+1)] beamNum/beamDen`, and `chainCount_even`:
  `c_(2n+2) = (4n+4) · u n`. With the e.g.f. of OEIS A058258 / A005981 (Luck 2013, Bala 2007)
  this reads `c_m = 2m · A005981(m-1)`; the permutation interpretation of that e.g.f. is the
  published theorem and is not formalized here.
* `pxp_even_mod_1000`: hence `c_(2n+2) = 4(n+1) z` with `z ≡ 1 + 70 n + 200 n (n-1) [ZMOD 1000]`.

## Method
The congruence needs one identity. Put `P n = 1 + 70 n + 200 n (n-1)` and
`U n = 1 + ∑_{k<n} 2 (-4)^(n-1-k) C(4n+3,4k+3) P k`. If `U n ≡ P n (mod 1000)` for all `n`, then
strong induction along `ud_rec` gives the congruence. For the identity, `16 (P n - U n)` is
written, by a fourth-roots-of-unity filter over `ℂ` with `y = 1 + i` (`y^4 = -4`), as a sum of
terms `a^n (α + β n + γ n²)` with `a ∈ {1, (2+i)^4, (2-i)^4} = {1, -7 ± 24 i}`. So it satisfies
the order-9 integer recurrence with characteristic polynomial `(x-1)^3 (x² + 14x + 625)^3`. Its
first nine values are divisible by `16000`, so all of them are.
-/
import APEX.PXP.Cantilever

namespace APEX.PXP.TwoUpTwoDown

open PowerSeries Complex Finset APEX.PXP.ChainEGF APEX.PXP.TopCoefficient APEX.PXP.Cantilever

set_option linter.deprecated false

/-! ## 1. Combinatorial sums -/

/-- Split a sum over `range (4(n+1))` into blocks of four. -/
lemma blocks {M : Type*} [AddCommMonoid M] (F : ℕ → M) (n : ℕ) :
    ∑ j ∈ range (4 * (n + 1)), F j =
      ∑ k ∈ range (n + 1), (F (4 * k) + F (4 * k + 1) + F (4 * k + 2) + F (4 * k + 3)) := by
  induction n with
  | zero => simp [sum_range_succ]
  | succ n ih =>
    rw [show 4 * (n + 1 + 1) = 4 * (n + 1) + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_succ, ih, sum_range_succ _ (n + 1),
      show 4 * (n + 1) + 1 + 1 = 4 * (n + 1) + 2 from rfl,
      show 4 * (n + 1) + 2 + 1 = 4 * (n + 1) + 3 from rfl]
    simp only [add_assoc]

lemma W0 {R : Type*} [CommRing R] (z : R) (N : ℕ) :
    ∑ j ∈ range (N + 1), (N.choose j : R) * z ^ j = (1 + z) ^ N := by
  rw [add_comm (1 : R) z, add_pow]
  exact sum_congr rfl (fun j _ => by ring)

lemma W1 {R : Type*} [CommRing R] (z : R) (M : ℕ) :
    ∑ j ∈ range (M + 2), ((M + 1).choose j : R) * z ^ j * (j : R) =
      ((M : R) + 1) * z * (1 + z) ^ M := by
  rw [sum_range_succ', ← W0 z M, mul_sum]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  refine sum_congr rfl (fun j _ => ?_)
  have h := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq M j).symm
  push_cast at h ⊢
  linear_combination z ^ (j + 1) * h

lemma W2 {R : Type*} [CommRing R] (z : R) (M : ℕ) :
    ∑ j ∈ range (M + 3), ((M + 2).choose j : R) * z ^ j * ((j : R) * ((j : R) - 1)) =
      ((M : R) + 2) * ((M : R) + 1) * z ^ 2 * (1 + z) ^ M := by
  rw [sum_range_succ', sum_range_succ', ← W0 z M, mul_sum]
  simp only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, add_zero, zero_add, sub_self]
  refine sum_congr rfl (fun j _ => ?_)
  have h1 := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq (M + 1) (j + 1)).symm
  have h2 := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq M j).symm
  push_cast at h1 h2 ⊢
  linear_combination z ^ (j + 2) * ((j : R) + 1) * h1 + z ^ (j + 2) * ((M : R) + 2) * h2

/-! ## 2. The fourth-roots-of-unity filter -/

lemma wsum (k r : ℕ) : (1 : ℂ) ^ (4 * k + r) + I ^ (4 * k + r) + (-1) ^ (4 * k + r) + (-I) ^ (4 * k + r)
    = 1 + I ^ r + (-1) ^ r + (-I) ^ r := by
  simp only [pow_add, pow_mul, I_pow_four, p4e, p4f, one_pow, one_mul]

lemma filter4 (G : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ range (4 * (n + 1)), ((1 : ℂ) ^ j + I ^ j + (-1) ^ j + (-I) ^ j) * G j =
      4 * ∑ k ∈ range (n + 1), G (4 * k) := by
  rw [blocks, mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  rw [wsum k 1, wsum k 2, wsum k 3, show 4 * k = 4 * k + 0 from rfl, wsum k 0]
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have hn2 : (-I) ^ 2 = -1 := by rw [neg_sq, I_sq]
  have hn3 : (-I) ^ 3 = I := by rw [pow_succ, hn2]; ring
  simp only [pow_zero, pow_one, h3, I_sq, hn2, hn3]
  norm_num

/-! ## 3. The key identity `U n ≡ P n (mod 1000)` -/

/-- Bala's quadratic. -/
def P (n : ℕ) : ℤ := 1 + 70 * n + 200 * n * ((n : ℤ) - 1)

/-- The right side of the integer recurrence, evaluated on `P`. -/
def U (n : ℕ) : ℤ :=
  1 + ∑ k ∈ range n, 2 * (-4) ^ (n - 1 - k) * ((4 * n + 3).choose (4 * k + 3) : ℤ) * P k

/-- The filtered binomial sum. -/
def V (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (-4) ^ k * ((4 * n + 3).choose (4 * k) : ℤ) * P (n - k)

/-- The error sequence `16 (P n - U n)`. -/
def e (n : ℕ) : ℤ := 16 * (P n - U n)

lemma V_eq (n : ℕ) : V n = P n - 2 * (U n - 1) := by
  rw [V, sum_range_succ', U, add_sub_cancel_left, ← sum_range_reflect, mul_sum]
  simp only [pow_zero, Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  rw [add_comm, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl (fun k hk => ?_)
  have hk : k < n := mem_range.1 hk
  rw [show n - 1 - k + 1 = n - k by omega, show n - (n - k) = k by omega,
    Nat.choose_symm_of_eq_add (show 4 * n + 3 = 4 * (n - k) + (4 * k + 3) by omega),
    show n - k = n - 1 - k + 1 by omega, pow_succ]
  ring

lemma e_eq (n : ℕ) : e n = 8 * V n + 8 * P n - 16 := by
  rw [e, V_eq]; ring

/-- `q0, q1`: the coefficients of `2 P(n - j/4)` in the falling-factorial basis of `j`. -/
def q0 (n : ℕ) : ℂ := 2 - 260 * n + 400 * (n : ℂ) ^ 2
def q1 (n : ℕ) : ℂ := 90 - 200 * n

lemma twoP (n k : ℕ) (hk : k ≤ n) :
    2 * (P (n - k) : ℂ) = q0 n + q1 n * ((4 * k : ℕ) : ℂ) +
      25 * (((4 * k : ℕ) : ℂ) * (((4 * k : ℕ) : ℂ) - 1)) := by
  simp only [P, q0, q1]
  push_cast [Nat.cast_sub hk]
  ring

/-- The binomial sum against `q0 + q1 j + 25 j (j-1)`, in closed form. -/
lemma Ssum (n : ℕ) (z : ℂ) :
    ∑ j ∈ range (4 * (n + 1)), ((4 * n + 3).choose j : ℂ) * z ^ j *
        (q0 n + q1 n * (j : ℂ) + 25 * ((j : ℂ) * ((j : ℂ) - 1))) =
      q0 n * (1 + z) ^ (4 * n + 3) + q1 n * (4 * n + 3) * z * (1 + z) ^ (4 * n + 2) +
        25 * ((4 * n + 3) * (4 * n + 2)) * z ^ 2 * (1 + z) ^ (4 * n + 1) := by
  have h0 := W0 z (4 * n + 3)
  have h1 := W1 z (4 * n + 2)
  have h2 := W2 z (4 * n + 1)
  rw [show 4 * n + 2 + 1 = 4 * n + 3 by ring, show 4 * n + 2 + 2 = 4 * (n + 1) by ring] at h1
  rw [show 4 * n + 1 + 2 = 4 * n + 3 by ring, show 4 * n + 1 + 3 = 4 * (n + 1) by ring] at h2
  rw [show 4 * n + 3 + 1 = 4 * (n + 1) by ring] at h0
  calc _ = q0 n * ∑ j ∈ range (4 * (n + 1)), ((4 * n + 3).choose j : ℂ) * z ^ j
        + q1 n * ∑ j ∈ range (4 * (n + 1)), ((4 * n + 3).choose j : ℂ) * z ^ j * (j : ℂ)
        + 25 * ∑ j ∈ range (4 * (n + 1)),
            ((4 * n + 3).choose j : ℂ) * z ^ j * ((j : ℂ) * ((j : ℂ) - 1)) := by
          rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl (fun j _ => by ring)
    _ = _ := by rw [h0, h1, h2]; push_cast; ring

/-- `y = 1 + i`. -/
abbrev y : ℂ := I + 1

lemma y_pow (k : ℕ) : y ^ (4 * k) = (-4 : ℂ) ^ k := by rw [pow_mul, p4a]

/-- The four-term closed form of `8 V n`. -/
noncomputable def term (n : ℕ) (z : ℂ) : ℂ :=
  q0 n * (1 + z) ^ (4 * n + 3) + q1 n * (4 * n + 3) * z * (1 + z) ^ (4 * n + 2) +
    25 * ((4 * n + 3) * (4 * n + 2)) * z ^ 2 * (1 + z) ^ (4 * n + 1)

lemma V_closed (n : ℕ) :
    8 * (V n : ℂ) = term n y + term n (I * y) + term n (-1 * y) + term n (-I * y) := by
  have hG : ∀ k ∈ range (n + 1),
      2 * ((-4 : ℂ) ^ k * ((4 * n + 3).choose (4 * k) : ℂ) * (P (n - k) : ℂ)) =
      ((4 * n + 3).choose (4 * k) : ℂ) * y ^ (4 * k) *
        (q0 n + q1 n * ((4 * k : ℕ) : ℂ) + 25 * (((4 * k : ℕ) : ℂ) * (((4 * k : ℕ) : ℂ) - 1))) := by
    intro k hk
    rw [y_pow, ← twoP n k (Nat.lt_succ_iff.1 (mem_range.1 hk))]
    ring
  have hV : 8 * (V n : ℂ) = 4 * ∑ k ∈ range (n + 1), ((4 * n + 3).choose (4 * k) : ℂ) * y ^ (4 * k) *
        (q0 n + q1 n * ((4 * k : ℕ) : ℂ) + 25 * (((4 * k : ℕ) : ℂ) * (((4 * k : ℕ) : ℂ) - 1))) := by
    rw [← sum_congr rfl hG, ← mul_sum, V]
    push_cast
    ring
  rw [hV, ← filter4 (fun j => ((4 * n + 3).choose j : ℂ) * y ^ j *
      (q0 n + q1 n * (j : ℂ) + 25 * ((j : ℂ) * ((j : ℂ) - 1)))) n]
  simp only [term, ← Ssum]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [mul_pow]
  ring

/-- Exponential-polynomial pieces `a^n (α + β n + γ n²)`. -/
noncomputable def pc (a α β γ : ℂ) (n : ℕ) : ℂ := a ^ n * (α + β * n + γ * (n : ℂ) ^ 2)

lemma term_eq (n : ℕ) (z : ℂ) : term n z =
    pc ((1 + z) ^ 4)
      (2 * (1 + z) ^ 3 + 270 * z * (1 + z) ^ 2 + 150 * z ^ 2 * (1 + z))
      (-260 * (1 + z) ^ 3 - 240 * z * (1 + z) ^ 2 + 500 * z ^ 2 * (1 + z))
      (400 * (1 + z) ^ 3 - 800 * z * (1 + z) ^ 2 + 400 * z ^ 2 * (1 + z)) n := by
  simp only [term, pc, q0, q1]
  rw [pow_add, pow_add, pow_add, pow_mul]
  ring

/-- Coefficients of `(x - 1)^3 (x^2 + 14 x + 625)^3`. -/
def cc (t : ℕ) : ℤ :=
  [-244140625, 716015625, -684742500, 199484756, 11951394, 1380990, 47980, 2340, 39, 1].getD t 0

lemma pc_rec (a α β γ : ℂ) (h : (a - 1) * (a ^ 2 + 14 * a + 625) = 0) (n : ℕ) :
    ∑ t ∈ range 10, (cc t : ℂ) * pc a α β γ (n + t) = 0 := by
  have h0 : (-244140625 : ℂ) + 716015625 * a - 684742500 * a ^ 2 + 199484756 * a ^ 3 +
      11951394 * a ^ 4 + 1380990 * a ^ 5 + 47980 * a ^ 6 + 2340 * a ^ 7 + 39 * a ^ 8 + a ^ 9 = 0 := by
    linear_combination (a ^ 6 + 26 * a ^ 5 + 1391 * a ^ 4 + 14636 * a ^ 3 + 357071 * a ^ 2
      - 763750 * a + 390625) * h
  have h1 : (716015625 : ℂ) * a - 2 * 684742500 * a ^ 2 + 3 * 199484756 * a ^ 3 +
      4 * 11951394 * a ^ 4 + 5 * 1380990 * a ^ 5 + 6 * 47980 * a ^ 6 + 7 * 2340 * a ^ 7 +
      8 * 39 * a ^ 8 + 9 * a ^ 9 = 0 := by
    linear_combination (9 * a ^ 6 + 195 * a ^ 5 + 8346 * a ^ 4 + 65862 * a ^ 3 + 1071213 * a ^ 2
      - 1145625 * a) * h
  have h2 : (716015625 : ℂ) * a - 4 * 684742500 * a ^ 2 + 9 * 199484756 * a ^ 3 +
      16 * 11951394 * a ^ 4 + 25 * 1380990 * a ^ 5 + 36 * 47980 * a ^ 6 + 49 * 2340 * a ^ 7 +
      64 * 39 * a ^ 8 + 81 * a ^ 9 = 0 := by
    linear_combination (81 * a ^ 6 + 1443 * a ^ 5 + 46410 * a ^ 4 + 292902 * a ^ 3
      + 3262389 * a ^ 2 - 1145625 * a) * h
  simp only [sum_range_succ, sum_range_zero, cc, pc]
  norm_num
  linear_combination a ^ n * (α + β * n + γ * (n : ℂ) ^ 2) * h0 +
    a ^ n * (β + 2 * γ * n) * h1 + a ^ n * γ * h2

lemma root_y : ((1 + y) ^ 4 - 1) * (((1 + y) ^ 4) ^ 2 + 14 * (1 + y) ^ 4 + 625) = 0 := by
  linear_combination (I ^ 10 + 24 * I ^ 9 + 263 * I ^ 8 + 1736 * I ^ 7 + 7670 * I ^ 6 +
    23816 * I ^ 5 + 52922 * I ^ 4 + 83384 * I ^ 3 + 88969 * I ^ 2 + 57440 * I + 16575) * I_sq

lemma root_Iy : ((1 + I * y) ^ 4 - 1) * (((1 + I * y) ^ 4) ^ 2 + 14 * (1 + I * y) ^ 4 + 625) = 0 := by
  linear_combination (I ^ 22 + 12 * I ^ 21 + 77 * I ^ 20 + 340 * I ^ 19 + 1144 * I ^ 18 +
    3092 * I ^ 17 + 6930 * I ^ 16 + 13144 * I ^ 15 + 21397 * I ^ 14 + 30212 * I ^ 13 +
    37349 * I ^ 12 + 40820 * I ^ 11 + 39898 * I ^ 10 + 35308 * I ^ 9 + 28572 * I ^ 8 +
    21152 * I ^ 7 + 14744 * I ^ 6 + 10736 * I ^ 5 + 9632 * I ^ 4 + 9024 * I ^ 3 +
    6656 * I ^ 2 + 2560 * I) * I_sq

lemma root_ny : ((1 + -1 * y) ^ 4 - 1) * (((1 + -1 * y) ^ 4) ^ 2 + 14 * (1 + -1 * y) ^ 4 + 625)
    = 0 := by
  linear_combination (I ^ 10 - I ^ 8 + 14 * I ^ 6 - 14 * I ^ 4 + 625 * I ^ 2 - 625) * I_sq

lemma root_nIy : ((1 + -I * y) ^ 4 - 1) * (((1 + -I * y) ^ 4) ^ 2 + 14 * (1 + -I * y) ^ 4 + 625)
    = 0 := by
  linear_combination (I ^ 22 + 12 * I ^ 21 + 53 * I ^ 20 + 76 * I ^ 19 - 152 * I ^ 18 -
    604 * I ^ 17 - 134 * I ^ 16 + 1792 * I ^ 15 + 1533 * I ^ 14 - 3316 * I ^ 13 -
    3979 * I ^ 12 + 5044 * I ^ 11 + 6370 * I ^ 10 - 7500 * I ^ 9 - 7620 * I ^ 8 +
    10688 * I ^ 7 + 7992 * I ^ 6 - 10992 * I ^ 5 - 5600 * I ^ 4 + 7360 * I ^ 3 +
    1536 * I ^ 2 - 2560 * I) * I_sq

lemma root_one : ((1 : ℂ) - 1) * ((1 : ℂ) ^ 2 + 14 * 1 + 625) = 0 := by ring

lemma term_rec (z : ℂ) (hz : ((1 + z) ^ 4 - 1) * (((1 + z) ^ 4) ^ 2 + 14 * (1 + z) ^ 4 + 625) = 0)
    (n : ℕ) : ∑ t ∈ range 10, (cc t : ℂ) * term (n + t) z = 0 := by
  simp only [term_eq]
  exact pc_rec _ _ _ _ hz n

lemma e_closed (n : ℕ) : (e n : ℂ) =
    term n y + term n (I * y) + term n (-1 * y) + term n (-I * y) +
      pc 1 (-8) (-1040) 1600 n := by
  rw [← V_closed, e_eq]
  simp only [pc, P, one_pow, one_mul]
  push_cast
  ring

/-- **The order-9 recurrence** for `e`. -/
theorem e_rec (n : ℕ) : ∑ t ∈ range 10, cc t * e (n + t) = 0 := by
  apply Int.cast_injective (α := ℂ)
  push_cast
  have hs : ∑ t ∈ range 10, (cc t : ℂ) * (e (n + t) : ℂ) =
      ∑ t ∈ range 10, (cc t : ℂ) * term (n + t) y + ∑ t ∈ range 10, (cc t : ℂ) * term (n + t) (I * y)
      + ∑ t ∈ range 10, (cc t : ℂ) * term (n + t) (-1 * y)
      + ∑ t ∈ range 10, (cc t : ℂ) * term (n + t) (-I * y)
      + ∑ t ∈ range 10, (cc t : ℂ) * pc 1 (-8) (-1040) 1600 (n + t) := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl (fun t _ => by rw [e_closed]; ring)
  rw [hs, term_rec y root_y, term_rec _ root_Iy, term_rec _ root_ny, term_rec _ root_nIy,
    pc_rec 1 _ _ _ root_one]
  ring

lemma e_init : ∀ n < 9, (16000 : ℤ) ∣ e n := by
  intro n hn
  interval_cases n <;>
  simp only [e, U, P, sum_range_succ, sum_range_zero, Nat.choose_eq_descFactorial_div_factorial] <;>
  norm_num [Nat.descFactorial, Nat.factorial]

theorem e_dvd (n : ℕ) : (16000 : ℤ) ∣ e n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 9 with hn | hn
    · exact e_init n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have h := e_rec m
    simp only [sum_range_succ, sum_range_zero, cc] at h
    norm_num at h
    obtain ⟨w0, h0⟩ := ih m (by omega)
    obtain ⟨w1, h1⟩ := ih (m + 1) (by omega)
    obtain ⟨w2, h2⟩ := ih (m + 2) (by omega)
    obtain ⟨w3, h3⟩ := ih (m + 3) (by omega)
    obtain ⟨w4, h4⟩ := ih (m + 4) (by omega)
    obtain ⟨w5, h5⟩ := ih (m + 5) (by omega)
    obtain ⟨w6, h6⟩ := ih (m + 6) (by omega)
    obtain ⟨w7, h7⟩ := ih (m + 7) (by omega)
    obtain ⟨w8, h8⟩ := ih (m + 8) (by omega)
    refine ⟨-(-244140625 * w0 + 716015625 * w1 - 684742500 * w2 + 199484756 * w3 +
      11951394 * w4 + 1380990 * w5 + 47980 * w6 + 2340 * w7 + 39 * w8), ?_⟩
    linear_combination h + 244140625 * h0 - 716015625 * h1 + 684742500 * h2 - 199484756 * h3 -
      11951394 * h4 - 1380990 * h5 - 47980 * h6 - 2340 * h7 - 39 * h8

/-- **Key identity.** `U n ≡ P n (mod 1000)` for every `n`. -/
theorem U_modEq (n : ℕ) : U n ≡ P n [ZMOD 1000] := by
  obtain ⟨w, hw⟩ := e_dvd n
  rw [Int.modEq_iff_dvd]
  exact ⟨w, by have : e n = 16 * (P n - U n) := rfl; linarith⟩

/-! ## 4. The e.g.f. `(sinh - sin)/(1 + cos cosh)` -/

/-- `sinh x - sin x`. -/
noncomputable def udNum : ℚ⟦X⟧ := sinhF - sin ℚ

/-- `k! ·` coefficient of `sinh - sin`: `2` at `k ≡ 3 (mod 4)`, else `0`. -/
def bS (k : ℕ) : ℤ := if k % 4 = 3 then 2 else 0

theorem coeff_udNum (n : ℕ) : coeff n udNum = (bS n : ℚ) / (n.factorial : ℚ) := by
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply (algebraMap ℚ ℂ).injective
  rw [← coeff_map]
  simp only [udNum, map_sub, φ_sin, φ_sinhF]
  simp only [map_add, coeff_CE]
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ n = 4 * j + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  simp only [pow_four_mul_add, p4e, p4f, I_pow_four, one_pow]
  rw [map_div₀, map_intCast, map_natCast]
  field_simp
  interval_cases r
  all_goals simp only [bS]
  all_goals norm_num
  all_goals ring_nf
  all_goals simp only [I_sq, I_pow_four]
  all_goals ring_nf

lemma beamDen_ne : constantCoeff beamDen ≠ 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_beamDen]
  simp [bD]

/-- The A131454 e.g.f. `(sinh x - sin x)/(1 + cos x cosh x)`. -/
noncomputable def udEGF : ℚ⟦X⟧ := udNum * beamDen⁻¹

/-- `beamNum / beamDen`, the odd part of the A058258 e.g.f. -/
noncomputable def pxpOdd : ℚ⟦X⟧ := beamNum * beamDen⁻¹

lemma div_mul_den (G : ℚ⟦X⟧) : G * beamDen⁻¹ * beamDen = G := by
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ beamDen_ne, mul_one]

/-- `N! [x^N] (F · beamDen) = ∑_j C(N,j) (j! [x^j] F) bD(N-j)`. -/
lemma conv (F : ℚ⟦X⟧) (N : ℕ) :
    (N.factorial : ℚ) * coeff N (F * beamDen) =
      ∑ j ∈ range (N + 1), (N.choose j : ℚ) * ((j.factorial : ℚ) * coeff j F) * (bD (N - j) : ℚ) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [coeff_beamDen, Nat.cast_choose ℚ hj']
  have h1 : (j.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((N - j).factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma bD_off (m r : ℕ) (hr : 0 < r) (hr' : r < 4) : bD (4 * m + r) = 0 := by
  rw [bD, if_neg (by omega), if_neg (by omega)]

lemma bD_on (m : ℕ) (hm : 0 < m) : bD (4 * m) = (-4) ^ m := by
  rw [bD, if_neg (by omega), if_pos (by omega), show 4 * m / 4 = m by omega]

/-- `x! [x^x] F` with `x = 4n + 3`. -/
noncomputable def seq (F : ℚ⟦X⟧) (n : ℕ) : ℚ :=
  ((4 * n + 3).factorial : ℚ) * coeff (4 * n + 3) F

/-- The recurrence for `F = G / beamDen` whenever `G` has `2/(4n+3)!` at `x^(4n+3)`. -/
lemma rec_of (G : ℚ⟦X⟧) (hG : ∀ n, coeff (4 * n + 3) G = 2 / ((4 * n + 3).factorial : ℚ))
    (n : ℕ) :
    2 * seq (G * beamDen⁻¹) n +
      ∑ k ∈ range n, ((4 * n + 3).choose (4 * k + 3) : ℚ) * (-4) ^ (n - k) *
        seq (G * beamDen⁻¹) k = 2 := by
  have h := conv (G * beamDen⁻¹) (4 * n + 3)
  rw [div_mul_den, hG, show 4 * n + 3 + 1 = 4 * (n + 1) by ring, blocks] at h
  have hf : ((4 * n + 3).factorial : ℚ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hf] at h
  have key : ∀ k ∈ range (n + 1),
      ((4 * n + 3).choose (4 * k) : ℚ) * (((4 * k).factorial : ℚ) * coeff (4 * k) (G * beamDen⁻¹)) *
          (bD (4 * n + 3 - 4 * k) : ℚ) +
        ((4 * n + 3).choose (4 * k + 1) : ℚ) *
          (((4 * k + 1).factorial : ℚ) * coeff (4 * k + 1) (G * beamDen⁻¹)) *
          (bD (4 * n + 3 - (4 * k + 1)) : ℚ) +
        ((4 * n + 3).choose (4 * k + 2) : ℚ) *
          (((4 * k + 2).factorial : ℚ) * coeff (4 * k + 2) (G * beamDen⁻¹)) *
          (bD (4 * n + 3 - (4 * k + 2)) : ℚ) +
        ((4 * n + 3).choose (4 * k + 3) : ℚ) * seq (G * beamDen⁻¹) k *
          (bD (4 * n + 3 - (4 * k + 3)) : ℚ) =
      ((4 * n + 3).choose (4 * k + 3) : ℚ) * seq (G * beamDen⁻¹) k * (bD (4 * (n - k)) : ℚ) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [show 4 * n + 3 - 4 * k = 4 * (n - k) + 3 by omega,
      show 4 * n + 3 - (4 * k + 1) = 4 * (n - k) + 2 by omega,
      show 4 * n + 3 - (4 * k + 2) = 4 * (n - k) + 1 by omega,
      show 4 * n + 3 - (4 * k + 3) = 4 * (n - k) by omega,
      bD_off _ 3 (by norm_num) (by norm_num), bD_off _ 2 (by norm_num) (by norm_num),
      bD_off _ 1 (by norm_num) (by norm_num)]
    simp
  simp only [seq] at key
  rw [sum_congr rfl key, sum_range_succ, Nat.sub_self, Nat.mul_zero] at h
  have hb0 : (bD 0 : ℚ) = 2 := by simp [bD]
  rw [Nat.choose_self, hb0, Nat.cast_one] at h
  have hs : ∑ k ∈ range n, ((4 * n + 3).choose (4 * k + 3) : ℚ) * (-4) ^ (n - k) *
      seq (G * beamDen⁻¹) k = ∑ k ∈ range n, ((4 * n + 3).choose (4 * k + 3) : ℚ) *
      (((4 * k + 3).factorial : ℚ) * coeff (4 * k + 3) (G * beamDen⁻¹)) * (bD (4 * (n - k)) : ℚ) := by
    refine sum_congr rfl (fun k hk => ?_)
    have hk' : k < n := mem_range.1 hk
    rw [bD_on _ (by omega), seq]
    push_cast
    ring
  rw [hs, seq]
  linarith

lemma coeff_udNum_rec (n : ℕ) : coeff (4 * n + 3) udNum = 2 / ((4 * n + 3).factorial : ℚ) := by
  rw [coeff_udNum, bS, if_pos (by omega)]; norm_num

lemma coeff_beamNum_rec (n : ℕ) :
    coeff (4 * n + 3) beamNum = 2 / ((4 * n + 3).factorial : ℚ) := by
  rw [coeff_beamNum, bN, if_neg (by omega), if_pos (by omega)]; norm_num

/-- **The integer recurrence for A131454.** -/
theorem ud_rec (n : ℕ) :
    2 * seq udEGF n + ∑ k ∈ range n, ((4 * n + 3).choose (4 * k + 3) : ℚ) * (-4) ^ (n - k) *
      seq udEGF k = 2 :=
  rec_of udNum coeff_udNum_rec n

/-- Uniqueness: the recurrence determines the sequence. -/
lemma rec_unique (x w : ℕ → ℚ)
    (hx : ∀ n, 2 * x n + ∑ k ∈ range n, ((4 * n + 3).choose (4 * k + 3) : ℚ) * (-4) ^ (n - k) * x k = 2)
    (hw : ∀ n, 2 * w n + ∑ k ∈ range n, ((4 * n + 3).choose (4 * k + 3) : ℚ) * (-4) ^ (n - k) * w k = 2)
    (n : ℕ) : x n = w n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := hx n
    have h2 := hw n
    rw [sum_congr rfl (fun k hk => by rw [ih k (mem_range.1 hk)])] at h1
    linarith

/-- **Integrality and Bala's congruence** for any solution of the recurrence. -/
lemma rec_modEq (x : ℕ → ℚ)
    (hx : ∀ n, 2 * x n + ∑ k ∈ range n, ((4 * n + 3).choose (4 * k + 3) : ℚ) * (-4) ^ (n - k) * x k = 2)
    (n : ℕ) : ∃ z : ℤ, x n = z ∧ z ≡ P n [ZMOD 1000] := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    choose! z hz hzP using ih
    refine ⟨1 + ∑ k ∈ range n, 2 * (-4) ^ (n - 1 - k) * ((4 * n + 3).choose (4 * k + 3) : ℤ) * z k,
      ?_, ?_⟩
    · have h := hx n
      have hs : ∑ k ∈ range n, ((4 * n + 3).choose (4 * k + 3) : ℚ) * (-4) ^ (n - k) * x k =
          -2 * ∑ k ∈ range n, 2 * (-4) ^ (n - 1 - k) * ((4 * n + 3).choose (4 * k + 3) : ℚ) *
            (z k : ℚ) := by
        rw [mul_sum]
        refine sum_congr rfl (fun k hk => ?_)
        have hk' : k < n := mem_range.1 hk
        rw [hz k hk', show n - k = n - 1 - k + 1 by omega, pow_succ]
        ring
      push_cast
      linarith
    · have hU := U_modEq n
      refine Int.ModEq.trans ?_ hU
      rw [U]
      refine Int.ModEq.add_left _ ?_
      unfold Int.ModEq
      rw [Finset.sum_int_mod]
      conv_rhs => rw [Finset.sum_int_mod]
      congr 1
      exact sum_congr rfl (fun k hk => Int.ModEq.mul_left _ (hzP k (mem_range.1 hk)))

/-- **Bala's congruence for OEIS A131454 (mod 1000).** For every `n`, the number
`a(n) = (4n+3)! [x^(4n+3)] (sinh x - sin x)/(1 + cos x cosh x)` is an integer with
`a(n) ≡ 1 + 70 n + 200 n (n - 1) (mod 1000)`. -/
theorem bala_mod_1000 (n : ℕ) :
    ∃ z : ℤ, seq udEGF n = z ∧ z ≡ 1 + 70 * n + 200 * n * ((n : ℤ) - 1) [ZMOD 1000] :=
  rec_modEq _ ud_rec n

theorem bala_mod_100 (n : ℕ) : ∃ z : ℤ, seq udEGF n = z ∧ z ≡ 1 + 70 * n [ZMOD 100] := by
  obtain ⟨z, hz, hm⟩ := bala_mod_1000 n
  refine ⟨z, hz, ?_⟩
  have h := Int.ModEq.of_mul_left 10 (show z ≡ _ [ZMOD 10 * 100] from hm)
  refine h.trans ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨-(2 * n * ((n : ℤ) - 1)), by ring⟩

theorem bala_mod_10 (n : ℕ) : ∃ z : ℤ, seq udEGF n = z ∧ z ≡ 1 [ZMOD 10] := by
  obtain ⟨z, hz, hm⟩ := bala_mod_100 n
  refine ⟨z, hz, ?_⟩
  have h := Int.ModEq.of_mul_left 10 (show z ≡ _ [ZMOD 10 * 10] from hm)
  refine h.trans ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨-(7 * n), by ring⟩

/-! ## 5. The PXP link -/

lemma egfLHS_eq : egfLHS = X * pxpOdd := by
  have h := congrArg (· * beamDen⁻¹) cantilever_egf
  rw [mul_assoc, PowerSeries.mul_inv_cancel _ beamDen_ne, mul_one] at h
  rw [h, pxpOdd, mul_assoc]

/-- **PXP top coefficients through the odd A058258 e.g.f.**:
`c_(m+1) = (2m+2) · (2m+1)! [x^(2m+1)] beamNum/beamDen`. -/
theorem chainCount_eq (m : ℕ) :
    (chainCount (m + 1) : ℚ) =
      (2 * m + 2) * (((2 * m + 1).factorial : ℚ) * coeff (2 * m + 1) pxpOdd) := by
  have h := coeff_egfLHS_even (m + 1)
  rw [egfLHS_eq, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, coeff_succ_X_mul,
    Nat.factorial_succ] at h
  have hf : ((2 * m + 1).factorial : ℚ) ≠ 0 := by positivity
  rw [h]
  push_cast
  field_simp
  ring

/-- **PXP even top coefficients are 2-up-2-down numbers**: `c_(2n+2) = (4n+4) a(n)`. -/
theorem chainCount_even (n : ℕ) : (chainCount (2 * n + 2) : ℚ) = (4 * n + 4) * seq udEGF n := by
  have h := chainCount_eq (2 * n + 1)
  rw [show 2 * n + 1 + 1 = 2 * n + 2 by ring, show 2 * (2 * n + 1) + 1 = 4 * n + 3 by ring] at h
  have hu := rec_unique (seq pxpOdd) (seq udEGF) (rec_of beamNum coeff_beamNum_rec) ud_rec n
  rw [h, ← hu, seq]
  push_cast
  ring

/-- **Bala's congruence transported to PXP**:
`c_(2n+2) = 4(n+1) z` with `z ≡ 1 + 70 n + 200 n (n-1) (mod 1000)`. -/
theorem pxp_even_mod_1000 (n : ℕ) :
    ∃ z : ℤ, (chainCount (2 * n + 2) : ℤ) = 4 * (n + 1) * z ∧
      z ≡ 1 + 70 * n + 200 * n * ((n : ℤ) - 1) [ZMOD 1000] := by
  obtain ⟨z, hz, hm⟩ := bala_mod_1000 n
  refine ⟨z, ?_, hm⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [chainCount_even, hz]
  ring

end APEX.PXP.TwoUpTwoDown
