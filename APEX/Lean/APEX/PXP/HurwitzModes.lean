import APEX.PXP.FiniteSpectralPeriod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

namespace APEX.PXP.HurwitzModes

open scoped BigOperators
open APEX.PXP.FiniteSpectralPeriod

def expMode {R : Type*} [Monoid R] (b : R) (n : ℕ) : R := b ^ n

def convolution {R : Type*} [Semiring R] (f g : ℕ → R) (n : ℕ) : R :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : R) * f j * g (n-j)

theorem mode_convolution {R : Type*} [CommSemiring R] (b c : R) (n : ℕ) :
    convolution (expMode b) (expMode c) n = expMode (b+c) n := by
  rw [convolution, expMode, add_pow]
  apply Finset.sum_congr rfl
  intro j _
  unfold expMode
  ac_rfl

def expand {R ι : Type*} [Semiring R] [Fintype ι] (w b : ι → R) (n : ℕ) : R :=
  ∑ i, w i * b i ^ n

theorem convolution_expansions {R ι κ : Type*} [CommSemiring R] [Fintype ι] [Fintype κ]
    (w b : ι → R) (v c : κ → R) (n : ℕ) :
    convolution (expand w b) (expand v c) n =
      expand (fun i : ι × κ => w i.1 * v i.2) (fun i => b i.1 + c i.2) n := by
  unfold convolution expand
  simp only [Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg (fun z : R => w i * v j * z) (mode_convolution (b i) (c j) n)
  unfold convolution expMode at h
  rw [Finset.mul_sum] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro k _
  ac_rfl

theorem convolution_expansions_period {R ι κ : Type*} [CommSemiring R]
    [Fintype R] [Fintype ι] [Fintype κ]
    (w b : ι → R) (v c : κ → R) {n : ℕ} (hn : Fintype.card R ≤ n) :
    convolution (expand w b) (expand v c) (n+(Fintype.card R).factorial) =
      convolution (expand w b) (expand v c) n := by
  rw [convolution_expansions, convolution_expansions]
  exact exponential_sum_period _ _ hn

/-- With denominator constant coefficient one, a Hurwitz quotient is unique
over any ring with additive cancellation, including composite residue rings. -/
theorem convolution_cancel_normalized {R : Type*} [Ring R]
    (f g d : ℕ → R) (hd : d 0 = 1)
    (h : ∀ n, convolution f d n = convolution g d n) :
    f = g := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he := h n
    simp only [convolution, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
      one_mul, Nat.sub_self, hd, mul_one] at he
    have H :
        (∑ j ∈ Finset.range n, (n.choose j : R) * f j * d (n-j)) =
        (∑ j ∈ Finset.range n, (n.choose j : R) * g j * d (n-j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih j (Finset.mem_range.mp hj)]
    rw [H] at he
    exact add_left_cancel he

/-- A finite exponential witness for the numerator equation identifies its quotient
without invertibility assumptions on factorials. -/
theorem quotient_period_of_witness {R ι : Type*} [CommRing R] [Fintype R] [Fintype ι]
    (q d : ℕ → R) (hd : d 0 = 1) (w b : ι → R)
    (h : ∀ n, convolution q d n = convolution (expand w b) d n)
    {n : ℕ} (hn : Fintype.card R ≤ n) :
    q (n+(Fintype.card R).factorial) = q n := by
  have he := convolution_cancel_normalized q (expand w b) d hd h
  rw [he]
  exact exponential_sum_period w b hn

#print axioms convolution_cancel_normalized
#print axioms quotient_period_of_witness
#print axioms mode_convolution
#print axioms convolution_expansions
#print axioms convolution_expansions_period
end APEX.PXP.HurwitzModes
