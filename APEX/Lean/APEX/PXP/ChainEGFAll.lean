/-
# The chain EGF, for all `m`

Notation: `c_m = chainCount m` (`APEX.PXP.TopCoefficient`), `u`, `W`, `eps` from
`APEX.PXP.ChainEGF` (`c_m = 2m · u_m`), and the power series `egfDen`, `egfNum`, `egfRHS` from
`APEX.PXP.ChainEGFLiteral`. These are built from Mathlib's `exp`, `sin`, `cos` with `rescale (1/2)`.

## Proved
* `conv_wR_eq_numA`: the two-variable EGF `Ω(x,t) = ∑ W_j(a) x^a t^b/(a! b!)` of the
  triangle (`a + b = 2j-2`) satisfies `Ω(x,t) · D(x+t) = Num(x,t)` coefficientwise, where
  `D(s) = cosh(s/2)cos(s/2) - sinh(s/2)sin(s/2)` and
  `Num = Re cosh(ω₀x - ω̄₀t) - Im cosh(ω₀x + ω̄₀t)`, `ω₀ = (1+i)/2` (explicit coefficients
  `numA`). The proof uses uniqueness for the reflected transport system `L²F = Fᵀ`,
  `L = ∂_t - ∂_x`, with the boundary data `F(x,0)`, `LF(x,0)` (`unique_zero`). It also uses
  the triangle's identity `L²W = Wᵀ` (`wA_second`) and the fact that `L` commutes with
  multiplication by `D(x+t)` (`Lop_conv`).
* `recurrence_all`: for every `m ≥ 1`,
  `∑_{j<m} C(2m-1,2j) ε_j 2^{m-1-j} u_{m-j} = ε_{m-1}`.
* `egfLHS_mul_den`, `corrected_egf`: as formal power series over `ℚ`,
  `∑_{m≥1} c_m s^{2m}/(2m)! = 2s sinh(s/2)cos(s/2) / (cosh(s/2)cos(s/2) - sinh(s/2)sin(s/2))`.
  The coefficients of the right side come from the Gaussian binomial sums
  `Re/Im (1+i)^n` (`gaussSum_even`, `gaussSum_odd`).
-/
import APEX.PXP.ChainEGF
import APEX.PXP.ChainEGFLiteral
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace APEX.PXP.ChainEGF

open Finset

set_option linter.deprecated false

/-! ### Binomial convolution of two-index arrays (EGF product with `D(x+t)`) -/

/-- `conv d f` is the coefficient array of `D(x+t) · F(x,t)` in the EGF normalisation
(`x^a t^b / (a! b!)`), where `D(s) = ∑ d n s^n / n!`. -/
def conv (d : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ i ∈ range (a + 1), ∑ k ∈ range (b + 1),
    (a.choose i : ℝ) * ((b.choose k : ℝ) * (d (i + k) * f (a - i) (b - k)))

/-- The transport operator `L = ∂_t - ∂_x` on coefficient arrays. -/
def Lop (f : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ := f a (b + 1) - f (a + 1) b

lemma conv_succ_right (d : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (a b : ℕ) :
    conv d f a (b + 1) = conv d (fun x y => f x (y + 1)) a b +
      conv (fun n => d (n + 1)) f a b := by
  unfold conv
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  have key : ∑ k ∈ range (b + 2), ((b + 1).choose k : ℝ) * (d (i + k) * f (a - i) (b + 1 - k)) =
      ∑ k ∈ range (b + 1), (b.choose k : ℝ) * (d (i + k) * f (a - i) (b - k + 1)) +
      ∑ k ∈ range (b + 1), (b.choose k : ℝ) * (d (i + k + 1) * f (a - i) (b - k)) := by
    rw [sum_choose_succ_mul (fun k l => d (i + k) * f (a - i) l) b]
    congr 1
    · refine sum_congr rfl (fun k hk => ?_)
      have : k < b + 1 := mem_range.1 hk
      rw [show b + 1 - k = b - k + 1 by omega]
  simp only [← mul_sum, ← mul_add]
  rw [show b + 1 + 1 = b + 2 from rfl, key]

lemma conv_transpose (d : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (a b : ℕ) :
    conv d (fun x y => f y x) a b = conv d f b a := by
  unfold conv
  rw [sum_comm]
  refine sum_congr rfl (fun k _ => sum_congr rfl (fun i _ => ?_))
  rw [add_comm i k]; ring

lemma conv_succ_left (d : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (a b : ℕ) :
    conv d f (a + 1) b = conv d (fun x y => f (x + 1) y) a b +
      conv (fun n => d (n + 1)) f a b := by
  rw [← conv_transpose d f b (a + 1), conv_succ_right]
  beta_reduce
  rw [conv_transpose d (fun x y => f (x + 1) y) b a, conv_transpose (fun n => d (n + 1)) f b a]

lemma conv_sub (d : ℕ → ℝ) (f g : ℕ → ℕ → ℝ) (a b : ℕ) :
    conv d (fun x y => f x y - g x y) a b = conv d f a b - conv d g a b := by
  unfold conv
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun k _ => ?_)
  ring

lemma Lop_conv (d : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (a b : ℕ) :
    Lop (conv d f) a b = conv d (Lop f) a b := by
  unfold Lop
  rw [conv_succ_right, conv_succ_left, conv_sub]
  ring

/-! ### Uniqueness for the reflected transport system `L² f = fᵀ` -/

lemma unique_zero (f : ℕ → ℕ → ℝ) (h0 : ∀ a, f a 0 = 0) (h1 : ∀ a, Lop f a 0 = 0)
    (h2 : ∀ a c, Lop (Lop f) a c = f c a) : ∀ a b, f a b = 0 := by
  have key : ∀ n, ∀ b, ∀ a, a + b = n → f a b = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro b
      induction b using Nat.strong_induction_on with
      | _ b ihb =>
        intro a hab
        rcases b with _ | _ | c
        · exact h0 a
        · have := h1 a
          unfold Lop at this
          rw [h0] at this; linarith
        · have := h2 a c
          unfold Lop at this
          have e1 := ihb (c + 1) (by omega) (a + 1) (by omega)
          have e2 := ihb c (by omega) (a + 2) (by omega)
          have e3 := ihn (c + a) (by omega) a c (by omega)
          rw [e3] at this
          simp only [show a + 1 + 1 = a + 2 by ring] at this
          linarith
  intro a b
  exact key (a + b) b a rfl

/-! ### The triangle as a two-index array -/

/-- `wA a b = W_j(a)` on the antidiagonal `a + b = 2j - 2`, zero at odd total degree. -/
def wA (a b : ℕ) : ℕ := if Even (a + b) then W ((a + b) / 2 + 1) a else 0

lemma sum_range_tri' (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (n + 1), (n + 1 - i) * f i =
      ∑ i ∈ range n, (n - i) * f i + ∑ i ∈ range (n + 1), f i := by
  rw [sum_range_tri f (n + 1), show n + 1 - 1 = n by omega, add_comm]

lemma W_second (j p : ℕ) (hp : p ≤ 2 * j) :
    W (j + 2) p + W (j + 2) (p + 2) = 2 * W (j + 2) (p + 1) + W (j + 1) (2 * j - p) := by
  have hW : ∀ q, W (j + 2) q = ∑ y ∈ range (2 * j + 1 - q),
      (2 * j + 1 - q - y) * W (j + 1) y := by
    intro q
    show ∑ y ∈ range (2 * (j + 1) - q - 1), (2 * (j + 1) - q - 1 - y) * W (j + 1) y = _
    rw [show 2 * (j + 1) - q - 1 = 2 * j + 1 - q by omega]
  rw [hW, hW, hW]
  obtain ⟨M, hM⟩ : ∃ M, 2 * j - p = M := ⟨_, rfl⟩
  rw [show 2 * j + 1 - p = M + 1 by omega, show 2 * j + 1 - (p + 1) = M by omega,
    show 2 * j + 1 - (p + 2) = M - 1 by omega, hM]
  set f := W (j + 1)
  rcases M with _ | M
  · simp
  · rw [show M + 1 - 1 = M by omega, sum_range_tri' f (M + 1), sum_range_tri' f M,
      sum_range_succ (fun i => f i) (M + 1)]
    ring

lemma wA_zero (a : ℕ) : wA a 0 = if a = 0 then 1 else 0 := by
  unfold wA
  rw [add_zero]
  split_ifs with h1 h2
  · subst h2; rfl
  · obtain ⟨r, hr⟩ := h1
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [show (a / 2 + 1) = s + 2 by omega]
    show ∑ y ∈ range (2 * (s + 1) - a - 1), (2 * (s + 1) - a - 1 - y) * W (s + 1) y = 0
    rw [show 2 * (s + 1) - a - 1 = 0 by omega]; simp
  · subst_vars; exact absurd ⟨0, rfl⟩ h1
  · rfl

lemma wA_one (a : ℕ) : wA a 1 = 0 := by
  unfold wA
  split_ifs with h1
  · obtain ⟨r, hr⟩ := h1
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [show ((a + 1) / 2 + 1) = s + 2 by omega]
    show ∑ y ∈ range (2 * (s + 1) - a - 1), (2 * (s + 1) - a - 1 - y) * W (s + 1) y = 0
    rw [show 2 * (s + 1) - a - 1 = 0 by omega]; simp
  · rfl

lemma wA_second (a c : ℕ) : wA a (c + 2) + wA (a + 2) c = 2 * wA (a + 1) (c + 1) + wA c a := by
  unfold wA
  by_cases h : Even (a + c)
  · obtain ⟨j, hj⟩ := h
    have e1 : Even (a + (c + 2)) := ⟨j + 1, by omega⟩
    have e2 : Even (a + 2 + c) := ⟨j + 1, by omega⟩
    have e3 : Even (a + 1 + (c + 1)) := ⟨j + 1, by omega⟩
    have e4 : Even (c + a) := ⟨j, by omega⟩
    rw [if_pos e1, if_pos e2, if_pos e3, if_pos e4,
      show (a + (c + 2)) / 2 + 1 = j + 2 by omega, show (a + 2 + c) / 2 + 1 = j + 2 by omega,
      show (a + 1 + (c + 1)) / 2 + 1 = j + 2 by omega, show (c + a) / 2 + 1 = j + 1 by omega,
      W_second j a (by omega), show 2 * j - a = c by omega]
  · have o1 : ¬ Even (a + (c + 2)) := fun ⟨r, hr⟩ => h ⟨r - 1, by omega⟩
    have o2 : ¬ Even (a + 2 + c) := fun ⟨r, hr⟩ => h ⟨r - 1, by omega⟩
    have o3 : ¬ Even (a + 1 + (c + 1)) := fun ⟨r, hr⟩ => h ⟨r - 1, by omega⟩
    have o4 : ¬ Even (c + a) := fun ⟨r, hr⟩ => h ⟨r, by omega⟩
    rw [if_neg o1, if_neg o2, if_neg o3, if_neg o4]

lemma W_diff (t : ℕ) : W (t + 2) 0 = W (t + 2) 1 + u (t + 1) := by
  have h0 : W (t + 2) 0 = ∑ y ∈ range (2 * t + 1), (2 * t + 1 - y) * W (t + 1) y := by
    show ∑ y ∈ range (2 * (t + 1) - 0 - 1), (2 * (t + 1) - 0 - 1 - y) * W (t + 1) y = _
    rw [show 2 * (t + 1) - 0 - 1 = 2 * t + 1 by omega]
  have h1 : W (t + 2) 1 = ∑ y ∈ range (2 * t), (2 * t - y) * W (t + 1) y := by
    show ∑ y ∈ range (2 * (t + 1) - 1 - 1), (2 * (t + 1) - 1 - 1 - y) * W (t + 1) y = _
    rw [show 2 * (t + 1) - 1 - 1 = 2 * t by omega]
  rw [h0, h1, sum_range_tri', u, show 2 * (t + 1) - 1 = 2 * t + 1 by omega]

/-- Real-valued triangle array. -/
noncomputable def wR (a b : ℕ) : ℝ := (wA a b : ℝ)

lemma wR_LL (a c : ℕ) : Lop (Lop wR) a c = wR c a := by
  unfold Lop wR
  have := wA_second a c
  have h : ((wA a (c + 2) : ℕ) : ℝ) + (wA (a + 2) c : ℝ) =
      2 * (wA (a + 1) (c + 1) : ℝ) + (wA c a : ℝ) := by exact_mod_cast this
  simp only [show a + 1 + 1 = a + 2 by ring, show c + 1 + 1 = c + 2 by ring]
  linarith

lemma Lop_wR_zero (a : ℕ) : Lop wR a 0 = 0 := by
  unfold Lop wR
  rw [wA_one, wA_zero, if_neg (by omega)]; simp

lemma Lop_wR_odd (t : ℕ) : Lop wR 0 (2 * t + 1) = (u (t + 1) : ℝ) := by
  unfold Lop wR wA
  have e1 : Even (0 + (2 * t + 1 + 1)) := ⟨t + 1, by omega⟩
  have e2 : Even (0 + 1 + (2 * t + 1)) := ⟨t + 1, by omega⟩
  rw [if_pos e1, if_pos e2, show (0 + (2 * t + 1 + 1)) / 2 + 1 = t + 2 by omega,
    show (0 + 1 + (2 * t + 1)) / 2 + 1 = t + 2 by omega, W_diff]
  push_cast; ring

/-! ### The explicit numerator array (closed form, via `ZMod 4` periodic signs) -/

/-- `Re(i^r)`. -/
def cr (r : ZMod 4) : ℤ := if r = 0 then 1 else if r = 2 then -1 else 0
/-- `Im(i^r)`. -/
def si (r : ZMod 4) : ℤ := if r = 1 then 1 else if r = 3 then -1 else 0

/-- Integer part of the numerator coefficient: `Re(i^{b+n}) - Im((-i)^b i^n)`, `n = (a+b)/2`. -/
def numI (a b : ℕ) : ℤ := cr ((b + (a + b) / 2 : ℕ) : ZMod 4) - si ((3 * b + (a + b) / 2 : ℕ) : ZMod 4)

/-- EGF coefficients of `Num(x,t) = Re cosh(ω₀x - ω̄₀t) - Im cosh(ω₀x + ω̄₀t)`, `ω₀ = (1+i)/2`. -/
noncomputable def numA (a b : ℕ) : ℝ :=
  if Even (a + b) then (numI a b : ℝ) / 2 ^ ((a + b) / 2) else 0

/-- EGF coefficients of `D(s) = cosh(s/2)cos(s/2) - sinh(s/2)sin(s/2)`. -/
noncomputable def dA (n : ℕ) : ℝ := numA n 0

lemma numA_LL (a c : ℕ) : Lop (Lop numA) a c = numA c a := by
  unfold Lop numA
  simp only [show a + 1 + 1 = a + 2 by ring, show c + 1 + 1 = c + 2 by ring]
  by_cases h : Even (a + c)
  · obtain ⟨j, hj⟩ := h
    have e1 : Even (a + (c + 2)) := ⟨j + 1, by omega⟩
    have e2 : Even (a + 2 + c) := ⟨j + 1, by omega⟩
    have e3 : Even (a + 1 + (c + 1)) := ⟨j + 1, by omega⟩
    have e4 : Even (c + a) := ⟨j, by omega⟩
    rw [if_pos e1, if_pos e2, if_pos e3, if_pos e4,
      show (a + (c + 2)) / 2 = j + 1 by omega, show (a + 2 + c) / 2 = j + 1 by omega,
      show (a + 1 + (c + 1)) / 2 = j + 1 by omega, show (c + a) / 2 = j by omega]
    have key : numI a (c + 2) - 2 * numI (a + 1) (c + 1) + numI (a + 2) c = 2 * numI c a := by
      unfold numI
      rw [show (a + (c + 2)) / 2 = j + 1 by omega, show (a + 1 + (c + 1)) / 2 = j + 1 by omega,
        show (a + 2 + c) / 2 = j + 1 by omega, show (c + a) / 2 = j by omega]
      have ha : ((a : ℕ) : ZMod 4) = 2 * (j : ZMod 4) - (c : ZMod 4) := by
        have : ((a + c : ℕ) : ZMod 4) = ((j + j : ℕ) : ZMod 4) := by rw [hj]
        push_cast at this
        linear_combination this
      push_cast
      rw [ha]
      generalize (c : ZMod 4) = x
      generalize (j : ZMod 4) = y
      revert x y
      decide
    have key' : ((numI a (c + 2) : ℤ) : ℝ) - 2 * (numI (a + 1) (c + 1) : ℝ) +
        (numI (a + 2) c : ℝ) = 2 * (numI c a : ℝ) := by exact_mod_cast key
    rw [pow_succ]
    field_simp
    linear_combination key'
  · have o1 : ¬ Even (a + (c + 2)) := fun ⟨r, hr⟩ => h ⟨r - 1, by omega⟩
    have o2 : ¬ Even (a + 2 + c) := fun ⟨r, hr⟩ => h ⟨r - 1, by omega⟩
    have o3 : ¬ Even (a + 1 + (c + 1)) := fun ⟨r, hr⟩ => h ⟨r - 1, by omega⟩
    have o4 : ¬ Even (c + a) := fun ⟨r, hr⟩ => h ⟨r, by omega⟩
    rw [if_neg o1, if_neg o2, if_neg o3, if_neg o4]; ring

lemma Lop_numA_zero (a : ℕ) : Lop numA a 0 = 0 := by
  unfold Lop numA
  simp only [zero_add, add_zero]
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    have key : numI a 1 = numI (a + 1) 0 := by
      unfold numI
      simp only [add_zero, mul_one]
      rw [show (a + 1) / 2 = j by omega]
      push_cast
      generalize (j : ZMod 4) = y
      revert y
      decide
    rw [key]; ring
  · ring

/-! ### Identification of the triangle's EGF: `W(x,t) · D(x+t) = Num(x,t)` -/

lemma conv_wR_zero (a : ℕ) : conv dA wR a 0 = dA a := by
  unfold conv
  simp only [zero_add, range_one, sum_singleton, Nat.choose_zero_right, Nat.cast_one, one_mul,
    add_zero, Nat.sub_zero, wR, wA_zero]
  rw [sum_eq_single a]
  · simp
  · intro i hi hne
    rw [if_neg (by have := mem_range.1 hi; omega)]; simp
  · intro h; exact absurd (mem_range.2 (by omega)) h

theorem conv_wR_eq_numA : ∀ a b, conv dA wR a b = numA a b := by
  have h := unique_zero (fun a b => conv dA wR a b - numA a b) ?_ ?_ ?_
  · intro a b; have := h a b; beta_reduce at this; linarith
  · intro a
    show conv dA wR a 0 - numA a 0 = 0
    rw [conv_wR_zero, dA, sub_self]
  · intro a
    have e : Lop (fun a b => conv dA wR a b - numA a b) a 0 =
        Lop (conv dA wR) a 0 - Lop numA a 0 := by unfold Lop; ring
    rw [e, Lop_numA_zero, Lop_conv]
    unfold conv
    simp only [zero_add, range_one, sum_singleton, Nat.choose_zero_right, Nat.cast_one, one_mul,
      add_zero, Nat.sub_zero, Lop_wR_zero, mul_zero, sum_const_zero, sub_zero]
  · intro a c
    have e : Lop (Lop (fun a b => conv dA wR a b - numA a b)) a c =
        Lop (Lop (conv dA wR)) a c - Lop (Lop numA) a c := by unfold Lop; ring
    rw [e, numA_LL]
    have : Lop (Lop (conv dA wR)) a c = conv dA wR c a := by
      have h1 : Lop (conv dA wR) = conv dA (Lop wR) := by
        funext x y; exact Lop_conv dA wR x y
      rw [h1, Lop_conv]
      have h2 : Lop (Lop wR) = fun x y => wR y x := by funext x y; exact wR_LL x y
      rw [h2, conv_transpose]
    rw [this]

/-! ### Consequence: the recurrence for `u` for every `m` -/

lemma sum_range_even_odd (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (2 * n), f k = ∑ j ∈ range n, f (2 * j) + ∑ j ∈ range n, f (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

lemma eps_eq (j : ℕ) : eps j = cr (j : ZMod 4) - si (j : ZMod 4) := by
  have h : ((j : ℕ) : ZMod 4) = ((j % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod j 4).symm
  rw [h, eps]
  have : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hj : j % 4 <;> decide

lemma dA_odd (j : ℕ) : dA (2 * j + 1) = 0 := by
  unfold dA numA
  rw [if_neg (by rw [add_zero]; exact Nat.not_even_iff_odd.2 ⟨j, rfl⟩)]

lemma dA_even (j : ℕ) : dA (2 * j) = (eps j : ℝ) / 2 ^ j := by
  unfold dA numA
  rw [if_pos ⟨j, by omega⟩, show (2 * j + 0) / 2 = j by omega, eps_eq]
  congr 2
  unfold numI
  rw [show (2 * j + 0) / 2 = j by omega]
  push_cast; ring_nf

lemma Lop_numA_top (t : ℕ) : Lop numA 0 (2 * t + 1) = (eps t : ℝ) / 2 ^ t := by
  unfold Lop numA
  rw [if_pos ⟨t + 1, by omega⟩, if_pos ⟨t + 1, by omega⟩,
    show (0 + (2 * t + 1 + 1)) / 2 = t + 1 by omega,
    show (0 + 1 + (2 * t + 1)) / 2 = t + 1 by omega]
  have key : numI 0 (2 * t + 1 + 1) - numI (0 + 1) (2 * t + 1) = 2 * eps t := by
    rw [eps_eq]
    unfold numI
    rw [show (0 + (2 * t + 1 + 1)) / 2 = t + 1 by omega,
      show (0 + 1 + (2 * t + 1)) / 2 = t + 1 by omega]
    push_cast
    generalize (t : ZMod 4) = y
    revert y
    decide
  have key' : ((numI 0 (2 * t + 1 + 1) : ℤ) : ℝ) - (numI (0 + 1) (2 * t + 1) : ℝ) =
      2 * (eps t : ℝ) := by exact_mod_cast key
  rw [pow_succ, ← sub_div, key']
  field_simp

/-- **The recurrence `∑_{j<m} C(2m-1,2j) ε_j 2^{m-1-j} u_{m-j} = ε_{m-1}` holds for every
`m ≥ 1`.** -/
theorem recurrence_all (m : ℕ) (hm : 1 ≤ m) : recurrenceHolds m := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  have h := conv_wR_eq_numA
  have hL : Lop (conv dA wR) 0 (2 * t + 1) = Lop numA 0 (2 * t + 1) := by
    unfold Lop; rw [h, h]
  rw [Lop_conv, Lop_numA_top] at hL
  unfold conv at hL
  simp only [range_one, sum_singleton, Nat.choose_zero_right, Nat.cast_one, one_mul,
    zero_add, Nat.sub_zero] at hL
  rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, sum_range_even_odd] at hL
  simp only [dA_odd, zero_mul, mul_zero, sum_const_zero, add_zero] at hL
  have hterm : ∀ j ∈ range (t + 1), ((2 * t + 1).choose (2 * j) : ℝ) *
      (dA (2 * j) * Lop wR 0 (2 * t + 1 - 2 * j)) * 2 ^ t =
      ((2 * t + 1).choose (2 * j) : ℝ) * (eps j : ℝ) * 2 ^ (t - j) * (u (t + 1 - j) : ℝ) := by
    intro j hj
    have hj' : j ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [dA_even, show 2 * t + 1 - 2 * j = 2 * (t - j) + 1 by omega, Lop_wR_odd,
      show t - j + 1 = t + 1 - j by omega]
    rw [show (2 : ℝ) ^ t = 2 ^ (t - j) * 2 ^ j by rw [← pow_add]; congr 1; omega]
    field_simp
  have hR : ∑ j ∈ range (t + 1), ((2 * t + 1).choose (2 * j) : ℝ) * (eps j : ℝ) *
      2 ^ (t - j) * (u (t + 1 - j) : ℝ) = (eps t : ℝ) := by
    rw [← sum_congr rfl hterm, ← sum_mul, hL]
    field_simp
  unfold recurrenceHolds
  rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega, show t + 1 - 1 = t by omega]
  have hR' : ((∑ j ∈ range (t + 1), ((2 * t + 1).choose (2 * j) : ℤ) * eps j *
      2 ^ (t - j) * (u (t + 1 - j) : ℤ) : ℤ) : ℝ) = ((eps t : ℤ) : ℝ) := by
    push_cast; rw [← hR]
  have := Int.cast_injective (α := ℝ) hR'
  rw [← this]

/-! ### Part (b): the corrected EGF as an identity of formal power series over `ℚ` -/

section Series

open PowerSeries Complex APEX.PXP.TopCoefficient

lemma cr_succ : ∀ x : ZMod 4, cr (x + 1) = - si x := by decide
lemma si_succ : ∀ x : ZMod 4, si (x + 1) = cr x := by decide
lemma cr_add_two : ∀ x : ZMod 4, cr (x + 2) = - cr x := by decide
lemma si_add_two : ∀ x : ZMod 4, si (x + 2) = - si x := by decide

lemma I_pow_re_im (r : ℕ) :
    (I ^ r).re = (cr (r : ZMod 4) : ℝ) ∧ (I ^ r).im = (si (r : ZMod 4) : ℝ) := by
  induction r with
  | zero =>
    rw [pow_zero, show cr ((0 : ℕ) : ZMod 4) = 1 by decide, show si ((0 : ℕ) : ZMod 4) = 0 by decide]
    simp
  | succ r ih =>
    rw [pow_succ, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, ih.1, ih.2]
    push_cast
    rw [cr_succ, si_succ]
    push_cast
    constructor <;> ring

lemma one_add_I_pow (n : ℕ) :
    (1 + I) ^ n = ∑ m ∈ range (n + 1), (n.choose m : ℂ) * I ^ (n - m) := by
  rw [add_pow]
  refine sum_congr rfl (fun m _ => ?_)
  rw [one_pow, one_mul, mul_comm]

lemma one_add_I_re (n : ℕ) :
    ((1 + I) ^ n).re = ∑ m ∈ range (n + 1), (n.choose m : ℝ) * (cr ((n - m : ℕ) : ZMod 4) : ℝ) := by
  rw [one_add_I_pow, Complex.re_sum]
  refine sum_congr rfl (fun m _ => ?_)
  rw [Complex.mul_re, (I_pow_re_im _).1, (I_pow_re_im _).2]
  simp

lemma one_add_I_im (n : ℕ) :
    ((1 + I) ^ n).im = ∑ m ∈ range (n + 1), (n.choose m : ℝ) * (si ((n - m : ℕ) : ZMod 4) : ℝ) := by
  rw [one_add_I_pow, Complex.im_sum]
  refine sum_congr rfl (fun m _ => ?_)
  rw [Complex.mul_im, (I_pow_re_im _).1, (I_pow_re_im _).2]
  simp

lemma one_add_I_sq : (1 + I) ^ 2 = 2 * I := by
  ring_nf; rw [I_sq]; ring

lemma gaussSum_even (j : ℕ) :
    ∑ m ∈ range (2 * j + 1), ((2 * j).choose m : ℤ) *
      (cr ((2 * j - m : ℕ) : ZMod 4) - si ((2 * j - m : ℕ) : ZMod 4)) = 2 ^ j * eps j := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  simp only [mul_sub, sum_sub_distrib]
  rw [← one_add_I_re, ← one_add_I_im, pow_mul, one_add_I_sq, mul_pow,
    show (2 : ℂ) ^ j = ((2 ^ j : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, (I_pow_re_im j).1, (I_pow_re_im j).2, eps_eq]
  push_cast; ring

lemma gaussSum_odd (j : ℕ) :
    ∑ m ∈ range (2 * j + 1 + 1), ((2 * j + 1).choose m : ℤ) *
      cr ((2 * j + 1 - m : ℕ) : ZMod 4) = 2 ^ j * eps j := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [← one_add_I_re, pow_succ, pow_mul, one_add_I_sq, mul_pow,
    show (2 : ℂ) ^ j = ((2 ^ j : ℝ) : ℂ) by push_cast; rfl, mul_assoc,
    Complex.re_ofReal_mul, Complex.mul_re, (I_pow_re_im j).1, (I_pow_re_im j).2, eps_eq]
  simp

/-- `Re(i^i)` as the cosine sign pattern. -/
lemma cr_nat : ∀ i : ℕ, (cr (i : ZMod 4) : ℚ) = if Even i then (-1) ^ (i / 2) else 0
  | 0 => by simp [cr]
  | 1 => by simp [cr]; decide
  | i + 2 => by
    rw [show ((i + 2 : ℕ) : ZMod 4) = (i : ZMod 4) + 2 by push_cast; ring, cr_add_two]
    push_cast
    rw [cr_nat i, show (i + 2) / 2 = i / 2 + 1 by omega, pow_succ]
    simp only [Nat.even_add, even_two, iff_true]
    split_ifs <;> ring

lemma si_nat : ∀ i : ℕ, (si (i : ZMod 4) : ℚ) = if Even i then 0 else (-1) ^ (i / 2)
  | 0 => by simp [si]; decide
  | 1 => by simp [si]
  | i + 2 => by
    rw [show ((i + 2 : ℕ) : ZMod 4) = (i : ZMod 4) + 2 by push_cast; ring, si_add_two]
    push_cast
    rw [si_nat i, show (i + 2) / 2 = i / 2 + 1 by omega, pow_succ]
    simp only [Nat.even_add, even_two, iff_true]
    split_ifs <;> ring

lemma cr_of_odd {i : ℕ} (h : ¬ Even i) : cr (i : ZMod 4) = 0 := by
  have := cr_nat i; rw [if_neg h] at this; exact_mod_cast this

lemma si_of_even {i : ℕ} (h : Even i) : si (i : ZMod 4) = 0 := by
  have := si_nat i; rw [if_pos h] at this; exact_mod_cast this

/-- Parity indicator. -/
def ev (i : ℕ) : ℤ := if Even i then 1 else 0
/-- Odd indicator. -/
def od (i : ℕ) : ℤ := if Even i then 0 else 1

lemma coeff_coshH (i : ℕ) : coeff i coshH = (ev i : ℚ) / (2 ^ i * i.factorial) := by
  simp only [coshH, div_pow, one_pow, coeff_C_mul, map_add, coeff_rescale, coeff_exp, ev, Algebra.algebraMap_self,
    RingHom.id_apply]
  rcases Nat.even_or_odd i with h | h
  · rw [if_pos h, h.neg_one_pow]
    push_cast; field_simp; ring
  · rw [if_neg (Nat.not_even_iff_odd.2 h), h.neg_one_pow]
    push_cast; ring

lemma coeff_sinhH (i : ℕ) : coeff i sinhH = (od i : ℚ) / (2 ^ i * i.factorial) := by
  simp only [sinhH, div_pow, one_pow, coeff_C_mul, map_sub, coeff_rescale, coeff_exp, od, Algebra.algebraMap_self,
    RingHom.id_apply]
  rcases Nat.even_or_odd i with h | h
  · rw [if_pos h, h.neg_one_pow]
    push_cast; ring
  · rw [if_neg (Nat.not_even_iff_odd.2 h), h.neg_one_pow]
    push_cast; field_simp; ring

lemma coeff_cosH (i : ℕ) : coeff i cosH = (cr (i : ZMod 4) : ℚ) / (2 ^ i * i.factorial) := by
  simp only [cosH, coeff_rescale, PowerSeries.cos, coeff_mk, Algebra.algebraMap_self,
    RingHom.id_apply, cr_nat, div_pow, one_pow]
  split_ifs <;> field_simp <;> simp

lemma coeff_sinH (i : ℕ) : coeff i sinH = (si (i : ZMod 4) : ℚ) / (2 ^ i * i.factorial) := by
  simp only [sinH, coeff_rescale, PowerSeries.sin, coeff_mk, Algebra.algebraMap_self,
    RingHom.id_apply, si_nat, div_pow, one_pow]
  split_ifs <;> field_simp <;> simp

lemma coeff_prod_half (f g : ℚ⟦X⟧) (α β : ℕ → ℤ)
    (hf : ∀ i, coeff i f = (α i : ℚ) / (2 ^ i * i.factorial))
    (hg : ∀ i, coeff i g = (β i : ℚ) / (2 ^ i * i.factorial)) (n : ℕ) :
    coeff n (f * g) = ((∑ i ∈ range (n + 1), (n.choose i : ℤ) * α i * β (n - i) : ℤ) : ℚ) /
      (2 ^ n * n.factorial) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rw [Finset.sum_div]
  refine sum_congr rfl (fun i hi => ?_)
  have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [hf, hg, Nat.cast_choose ℚ hin,
    show (2 : ℚ) ^ n = 2 ^ i * 2 ^ (n - i) by rw [← pow_add]; congr 1; omega]
  have h1 : (i.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((n - i).factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma coeff_egfDen (n : ℕ) : coeff n egfDen =
    ((∑ i ∈ range (n + 1), (n.choose i : ℤ) *
      (ev i * cr ((n - i : ℕ) : ZMod 4) - od i * si ((n - i : ℕ) : ZMod 4)) : ℤ) : ℚ) /
      (2 ^ n * n.factorial) := by
  rw [egfDen, map_sub, coeff_prod_half coshH cosH ev (fun i => cr (i : ZMod 4)) coeff_coshH
    coeff_cosH, coeff_prod_half sinhH sinH od (fun i => si (i : ZMod 4)) coeff_sinhH coeff_sinH,
    ← sub_div]
  congr 1
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  ring

lemma coeff_egfDen_even (j : ℕ) :
    coeff (2 * j) egfDen = (eps j : ℚ) / (2 ^ j * (2 * j).factorial) := by
  rw [coeff_egfDen]
  have : ∑ i ∈ range (2 * j + 1), ((2 * j).choose i : ℤ) *
      (ev i * cr ((2 * j - i : ℕ) : ZMod 4) - od i * si ((2 * j - i : ℕ) : ZMod 4)) =
      ∑ i ∈ range (2 * j + 1), ((2 * j).choose i : ℤ) *
      (cr ((2 * j - i : ℕ) : ZMod 4) - si ((2 * j - i : ℕ) : ZMod 4)) := by
    refine sum_congr rfl (fun i hi => ?_)
    have hin : i ≤ 2 * j := Nat.lt_succ_iff.1 (mem_range.1 hi)
    by_cases h : Even i
    · have h' : Even (2 * j - i) := (Nat.even_sub hin).2 (by simp [h])
      simp [ev, od, h, si_of_even h']
    · have h' : ¬ Even (2 * j - i) := by rw [Nat.even_sub hin]; simp [h]
      simp [ev, od, h, cr_of_odd h']
  rw [this, gaussSum_even]
  push_cast
  rw [show (2 : ℚ) ^ (2 * j) = 2 ^ j * 2 ^ j by rw [← pow_add, two_mul]]
  have : ((2 * j).factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma coeff_egfDen_odd (j : ℕ) : coeff (2 * j + 1) egfDen = 0 := by
  rw [coeff_egfDen]
  have : ∑ i ∈ range (2 * j + 1 + 1), ((2 * j + 1).choose i : ℤ) *
      (ev i * cr ((2 * j + 1 - i : ℕ) : ZMod 4) - od i * si ((2 * j + 1 - i : ℕ) : ZMod 4)) = 0 := by
    refine sum_eq_zero (fun i hi => ?_)
    have hin : i ≤ 2 * j + 1 := Nat.lt_succ_iff.1 (mem_range.1 hi)
    by_cases h : Even i
    · have h' : ¬ Even (2 * j + 1 - i) := by
        rw [Nat.even_sub hin]; simp [h, Nat.even_add_one]
      simp [ev, od, h, cr_of_odd h']
    · have h' : Even (2 * j + 1 - i) := by
        rw [Nat.even_sub hin]; simp [h, Nat.even_add_one]
      simp [ev, od, h, si_of_even h']
  rw [this]; simp

lemma coeff_egfNum_succ (n : ℕ) : coeff (n + 1) egfNum =
    2 * (((∑ i ∈ range (n + 1), (n.choose i : ℤ) * od i * cr ((n - i : ℕ) : ZMod 4) : ℤ) : ℚ) /
      (2 ^ n * n.factorial)) := by
  have : egfNum = X * (C (2 : ℚ) * (sinhH * cosH)) := by unfold egfNum; ring
  rw [this, coeff_succ_X_mul, coeff_C_mul,
    coeff_prod_half sinhH cosH od (fun i => cr (i : ZMod 4)) coeff_sinhH coeff_cosH]

lemma coeff_egfNum_odd (j : ℕ) : coeff (2 * j + 1) egfNum = 0 := by
  rw [coeff_egfNum_succ]
  have : ∑ i ∈ range (2 * j + 1), ((2 * j).choose i : ℤ) * od i *
      cr ((2 * j - i : ℕ) : ZMod 4) = 0 := by
    refine sum_eq_zero (fun i hi => ?_)
    have hin : i ≤ 2 * j := Nat.lt_succ_iff.1 (mem_range.1 hi)
    by_cases h : Even i
    · simp [od, h]
    · have h' : ¬ Even (2 * j - i) := by rw [Nat.even_sub hin]; simp [h]
      simp [od, h, cr_of_odd h']
  rw [this]; simp

lemma coeff_egfNum_even (j : ℕ) :
    coeff (2 * j + 2) egfNum = (eps j : ℚ) / (2 ^ j * (2 * j + 1).factorial) := by
  rw [show 2 * j + 2 = 2 * j + 1 + 1 by ring, coeff_egfNum_succ]
  have : ∑ i ∈ range (2 * j + 1 + 1), ((2 * j + 1).choose i : ℤ) * od i *
      cr ((2 * j + 1 - i : ℕ) : ZMod 4) =
      ∑ i ∈ range (2 * j + 1 + 1), ((2 * j + 1).choose i : ℤ) *
      cr ((2 * j + 1 - i : ℕ) : ZMod 4) := by
    refine sum_congr rfl (fun i hi => ?_)
    have hin : i ≤ 2 * j + 1 := Nat.lt_succ_iff.1 (mem_range.1 hi)
    by_cases h : Even i
    · have h' : ¬ Even (2 * j + 1 - i) := by
        rw [Nat.even_sub hin]; simp [h, Nat.even_add_one]
      simp [od, h, cr_of_odd h']
    · simp [od, h]
  rw [this, gaussSum_odd]
  push_cast
  rw [pow_succ, show (2 : ℚ) ^ (2 * j) = 2 ^ j * 2 ^ j by rw [← pow_add, two_mul]]
  have : ((2 * j + 1).factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma chainCount_zero : chainCount 0 = 0 := by
  simp [chainCount, TopCoefficient.cnt]

/-- The corrected left side `∑_{m ≥ 1} #chains_m s^{2m}/(2m)!`. -/
noncomputable def egfLHS : ℚ⟦X⟧ :=
  mk fun n => if Even n then (chainCount (n / 2) : ℚ) / (n.factorial : ℚ) else 0

lemma coeff_egfLHS_even (l : ℕ) :
    coeff (2 * l) egfLHS = (chainCount l : ℚ) / ((2 * l).factorial : ℚ) := by
  rw [egfLHS, coeff_mk, if_pos ⟨l, by ring⟩, show 2 * l / 2 = l by omega]

lemma coeff_egfLHS_odd (l : ℕ) : coeff (2 * l + 1) egfLHS = 0 := by
  rw [egfLHS, coeff_mk, if_neg (Nat.not_even_iff_odd.2 ⟨l, rfl⟩)]

lemma sum_range_even_odd' (f : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ range (2 * n), f k = ∑ j ∈ range n, f (2 * j) + ∑ j ∈ range n, f (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

/-- **Corrected chain EGF, cleared of denominators:**
`(∑_{m≥1} c_m s^{2m}/(2m)!) · (cosh(s/2)cos(s/2) - sinh(s/2)sin(s/2)) = 2s sinh(s/2)cos(s/2)`. -/
theorem egfLHS_mul_den : egfLHS * egfDen = egfNum := by
  ext n
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · -- even degree
    rw [sum_range_succ, sum_range_even_odd']
    have hodd : ∑ j ∈ range m, coeff (2 * j + 1) egfLHS * coeff (2 * m - (2 * j + 1)) egfDen = 0 :=
      sum_eq_zero (fun j _ => by rw [coeff_egfLHS_odd, zero_mul])
    simp only at hodd ⊢
    rw [hodd, add_zero, show 2 * m - 2 * m = 2 * 0 by omega]
    have hs : ∑ j ∈ range m, coeff (2 * j) egfLHS * coeff (2 * m - 2 * j) egfDen +
        coeff (2 * m) egfLHS * coeff (2 * 0) egfDen =
        ∑ l ∈ range (m + 1), coeff (2 * l) egfLHS * coeff (2 * (m - l)) egfDen := by
      rw [sum_range_succ, Nat.sub_self]
      congr 1
      refine sum_congr rfl (fun l _ => ?_)
      rw [show 2 * m - 2 * l = 2 * (m - l) by omega]
    rw [hs]
    rcases m with _ | t
    · simp only [sum_range_one, Nat.sub_self, coeff_egfLHS_even, chainCount_zero]
      simp [coeff_zero_egfNum, chainCount_zero]
    · rw [sum_range_succ', coeff_egfLHS_even 0, chainCount_zero, Nat.cast_zero, zero_div,
        zero_mul, add_zero, show 2 * (t + 1) = 2 * t + 2 by ring, coeff_egfNum_even]
      rw [← sum_range_reflect]
      have hrec := recurrence_all (t + 1) (by omega)
      unfold recurrenceHolds at hrec
      rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega, show t + 1 - 1 = t by omega] at hrec
      have hrecQ : ∑ j ∈ range (t + 1), ((2 * t + 1).choose (2 * j) : ℚ) * (eps j : ℚ) *
          2 ^ (t - j) * (u (t + 1 - j) : ℚ) = (eps t : ℚ) := by
        have := congrArg (fun z : ℤ => (z : ℚ)) hrec
        push_cast at this
        rw [← this]
      have hterm : ∀ j ∈ range (t + 1),
          coeff (2 * (t + 1 - 1 - j + 1)) egfLHS * coeff (2 * (t + 1 - (t + 1 - 1 - j + 1))) egfDen =
          ((2 * t + 1).choose (2 * j) : ℚ) * (eps j : ℚ) * 2 ^ (t - j) * (u (t + 1 - j) : ℚ) /
            (2 ^ t * (2 * t + 1).factorial) := by
        intro j hj
        have hjt : j ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hj)
        obtain ⟨a, rfl⟩ : ∃ a, t = a + j := ⟨t - j, by omega⟩
        rw [show a + j + 1 - 1 - j + 1 = a + 1 by omega,
          show a + j + 1 - (a + 1) = j by omega, show a + j + 1 - j = a + 1 by omega,
          show a + j - j = a by omega, coeff_egfLHS_even, coeff_egfDen_even,
          chainCount_eq_two_mul_u a,
          Nat.cast_choose ℚ (show 2 * j ≤ 2 * (a + j) + 1 by omega),
          show 2 * (a + j) + 1 - 2 * j = 2 * a + 1 by omega,
          show 2 * (a + 1) = 2 * a + 1 + 1 by ring, Nat.factorial_succ (2 * a + 1), pow_add]
        push_cast
        have h1 : ((2 * a + 1).factorial : ℚ) ≠ 0 := by positivity
        have h2 : ((2 * j).factorial : ℚ) ≠ 0 := by positivity
        have h3 : ((2 * (a + j) + 1).factorial : ℚ) ≠ 0 := by positivity
        field_simp
      rw [sum_congr rfl hterm, ← Finset.sum_div, hrecQ]
  · -- odd degree: both sides vanish
    rw [coeff_egfNum_odd]
    refine sum_eq_zero (fun k hk => ?_)
    have hk' : k ≤ 2 * m + 1 := Nat.lt_succ_iff.1 (mem_range.1 hk)
    obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [show 2 * m + 1 - 2 * l = 2 * (m - l) + 1 by omega, coeff_egfDen_odd, mul_zero]
    · rw [coeff_egfLHS_odd, zero_mul]

/-- **Corrected chain EGF (all `m`).** As formal power series over `ℚ`,
`∑_{m ≥ 1} #chains_m s^{2m}/(2m)! = 2s sinh(s/2)cos(s/2) / (cosh(s/2)cos(s/2) - sinh(s/2)sin(s/2))`. -/
theorem corrected_egf : egfLHS = egfRHS := by
  rw [egfRHS, ← egfLHS_mul_den, mul_assoc,
    PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_egfDen]; norm_num), mul_one]

end Series

end APEX.PXP.ChainEGF

