import APEX.Quantum.CyclicSpeedLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Field

/-!
# A finite proof of the `N`-step speed limit for arbitrary spectra (APEX-QI-10)

Theorem (`nstep_speed_limit_unconditional`).  If a state with energies `E_k ≥ 0`
passes through `N` mutually orthogonal states at equal steps `τ`, then
`τ ⟨E⟩ ≥ π (N - 1) / N` (`ħ = 1`), for every `N ≥ 1`.  Sharp (clock state, APEX-QI-8).

The certificate is Vaaler's minorant of the sawtooth, written in the node form

  `f(θ) = (1/N²) Σ_k x_k A_N(θ - x_k) - (2/N) Σ_{j=1}^{N-1} sin jθ`,
  `x_k = 2πk/N`,  `A_N(y) = N + 2 Σ_{j=1}^{N-1} (N - j) cos jy` (`= N ·` Fejér kernel).

Instead of Beurling's function we use a finite argument:
* `A_N(y)(1 - cos y) = 1 - cos Ny` (Fejér), `Σ_k A_N(θ - x_k) = N²` (roots of unity);
* off the nodes `θ - f(θ) = (2 s²/N²) Σ_k a_k / sin² a_k + (2/N) Σ_j sin jθ` with
  `a_k = (θ - x_k)/2`, `s = sin(Nθ/2)`;
* `Γ(a) = -a cot a` is convex on `(-π, π)`; the secant inequality
  `Γ(a) - Γ(a - h) ≤ h Γ'(a)` (`secant`, proved by three elementary sign cases)
  telescopes along `a_k` to `Σ_k a_k / sin² a_k ≥ Σ_k cot a_k - N cot a_0`;
* `Σ_k cot a_k = N cot(Nθ/2)` (roots of unity) and Lagrange's sine sum close the gap.
-/

open Real Finset

namespace APEX.Quantum.VaalerProof

/-! ### Elementary trigonometric facts -/

theorem mul_cos_le_sin {x : ℝ} (h0 : 0 ≤ x) (hπ : x ≤ π) : x * cos x ≤ sin x := by
  rcases lt_or_ge x (π / 2) with h | h
  · have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h⟩
    have ht := le_tan h0 h
    rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    exact ht
  · have hc : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
    have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi h0 hπ
    nlinarith

theorem sin_mul_cos_le {x : ℝ} (h0 : 0 ≤ x) : sin x * cos x ≤ x := by
  have := sin_le (x := 2 * x) (by linarith)
  rw [sin_two_mul] at this
  linarith

theorem mul_cos_lt_sin {x : ℝ} (h0 : 0 < x) (hπ : x ≤ π) : x * cos x < sin x := by
  rcases lt_or_ge x (π / 2) with h | h
  · have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h⟩
    have ht := lt_tan h0 h
    rwa [tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
  · rcases hπ.eq_or_lt with rfl | hlt
    · simp [pi_pos]
    · have hc : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
      have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 hlt
      nlinarith

theorem sin_mul_cos_lt {x : ℝ} (h0 : 0 < x) : sin x * cos x < x := by
  have := sin_lt (x := 2 * x) (by linarith)
  rw [sin_two_mul] at this
  linarith

theorem sin_sq_le_sq {x : ℝ} (h0 : 0 ≤ x) : sin x ^ 2 ≤ x ^ 2 := by
  have h1 := sin_le h0
  have h2 : -x ≤ sin x := by
    rcases le_or_gt x π with hx | hx
    · have := sin_nonneg_of_nonneg_of_le_pi h0 hx; linarith
    · have := neg_one_le_sin x; linarith [two_le_pi]
  nlinarith

/-! ### The secant inequality for `Γ(a) = -a cot a` -/

/-- Cleared secant inequality: with `b = a - h`, `0 ≤ sin b · (h a sin b - b sin h sin a)`,
for `0 < h`, `-π < b`, `a < π`. -/
theorem secant_cleared {a h : ℝ} (hh : 0 < h) (ha : a < π) (hb : -π < a - h) :
    0 ≤ sin (a - h) * (h * a * sin (a - h) - (a - h) * sin h * sin a) := by
  have hpi := pi_pos
  rcases le_or_gt 0 (a - h) with hb0 | hb0
  · -- `b ≥ 0`
    set b := a - h with hbdef
    have hab : a = b + h := by rw [hbdef]; ring
    have hsb : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith)
    have P1 := mul_cos_le_sin hb0 (by linarith : b ≤ π)
    have P2 := sin_mul_cos_le hh.le
    have P3 := sin_sq_le_sq hh.le
    have P4 : 0 ≤ b * sin b := mul_nonneg hb0 hsb
    have hsa : sin a = sin b * cos h + cos b * sin h := by rw [hab, sin_add]
    have key : (a - h) * sin h * sin a ≤ h * a * sin b := by
      rw [hsa, ← hbdef, hab]
      have e1 := mul_le_mul_of_nonneg_left P2 P4
      have e2 := mul_le_mul_of_nonneg_right P1 (sq_nonneg (sin h))
      have e3 := mul_le_mul_of_nonneg_left P3 hsb
      nlinarith
    exact mul_nonneg hsb (by linarith)
  · rcases le_or_gt a 0 with ha0 | ha0
    · -- `a ≤ 0`, `b < 0`: put `p = -a`
      set p := -a with hp
      have hp0 : 0 ≤ p := by linarith
      have hpl : p + h < π := by linarith
      have hb' : a - h = -(p + h) := by rw [hp]; ring
      have ha' : a = -p := by rw [hp]; ring
      have hsb : sin (a - h) < 0 := by
        rw [hb']; rw [sin_neg]; have := sin_pos_of_pos_of_lt_pi (by linarith) hpl; linarith
      have Q1 := mul_cos_le_sin hp0 (by linarith : p ≤ π)
      have Q2 := mul_cos_le_sin hh.le (by linarith : h ≤ π)
      have sp : 0 ≤ sin p := sin_nonneg_of_nonneg_of_le_pi hp0 (by linarith)
      have sh : 0 ≤ sin h := sin_nonneg_of_nonneg_of_le_pi hh.le (by linarith)
      have key : h * a * sin (a - h) - (a - h) * sin h * sin a ≤ 0 := by
        rw [hb', ha', sin_neg, sin_neg, sin_add]
        have e1 := mul_le_mul_of_nonneg_left Q2 (mul_nonneg hp0 sp)
        have e2 := mul_le_mul_of_nonneg_left Q1 (mul_nonneg hh.le sh)
        nlinarith
      nlinarith
    · -- `a > 0`, `b < 0`: put `q = -b`
      set q := h - a with hq
      have hq0 : 0 < q := by linarith
      have hql : q < π := by linarith
      have hb' : a - h = -q := by rw [hq]; ring
      have hh' : h = a + q := by rw [hq]; ring
      have hsb : sin (a - h) < 0 := by
        rw [hb', sin_neg]; have := sin_pos_of_pos_of_lt_pi hq0 hql; linarith
      have R1 := sin_mul_cos_le ha0.le
      have R2 := mul_cos_le_sin hq0.le hql.le
      have R3 := sin_sq_le_sq ha0.le
      have sq : 0 ≤ sin q := sin_nonneg_of_nonneg_of_le_pi hq0.le hql.le
      have key : h * a * sin (a - h) - (a - h) * sin h * sin a ≤ 0 := by
        rw [hb', sin_neg, hh', sin_add]
        have e1 := mul_le_mul_of_nonneg_left R1 (mul_nonneg hq0.le sq)
        have e2 := mul_le_mul_of_nonneg_right R2 (sq_nonneg (sin a))
        have e3 := mul_le_mul_of_nonneg_left R3 sq
        nlinarith
      nlinarith

/-- Strict cleared secant inequality, for `sin a ≠ 0` and `sin (a - h) ≠ 0`. -/
theorem secant_cleared_pos {a h : ℝ} (hh : 0 < h) (ha : a < π) (hb : -π < a - h)
    (hsa0 : sin a ≠ 0) (hsb0 : sin (a - h) ≠ 0) :
    0 < sin (a - h) * (h * a * sin (a - h) - (a - h) * sin h * sin a) := by
  have hpi := pi_pos
  rcases le_or_gt 0 (a - h) with hb0 | hb0
  · -- `b ≥ 0`
    set b := a - h with hbdef
    have hab : a = b + h := by rw [hbdef]; ring
    have hb1 : 0 < b := hb0.lt_of_ne fun h => hsb0 (by rw [← h, sin_zero])
    have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi hb1 (by linarith)
    have P1 := mul_cos_le_sin hb0 (by linarith : b ≤ π)
    have P2 := sin_mul_cos_lt hh
    have P3 := sin_sq_le_sq hh.le
    have P4 : 0 < b * sin b := mul_pos hb1 hsb
    have hsa : sin a = sin b * cos h + cos b * sin h := by rw [hab, sin_add]
    have key : (a - h) * sin h * sin a < h * a * sin b := by
      rw [hsa, ← hbdef, hab]
      have e1 := mul_lt_mul_of_pos_left P2 P4
      have e2 := mul_le_mul_of_nonneg_right P1 (sq_nonneg (sin h))
      have e3 := mul_le_mul_of_nonneg_left P3 hsb.le
      nlinarith
    exact mul_pos hsb (by linarith)
  · rcases le_or_gt a 0 with ha0 | ha0
    · -- `a ≤ 0`, `b < 0`: put `p = -a`
      set p := -a with hp
      have hp0 : 0 < p := by
        have : a ≠ 0 := fun h => hsa0 (by rw [h, sin_zero])
        have := ha0.lt_of_ne this
        linarith
      have hpl : p + h < π := by linarith
      have hb' : a - h = -(p + h) := by rw [hp]; ring
      have ha' : a = -p := by rw [hp]; ring
      have hsb : sin (a - h) < 0 := by
        rw [hb']; rw [sin_neg]; have := sin_pos_of_pos_of_lt_pi (by linarith) hpl; linarith
      have Q1 := mul_cos_le_sin hp0.le (by linarith : p ≤ π)
      have Q2 := mul_cos_lt_sin hh (by linarith : h ≤ π)
      have sp : 0 < sin p := sin_pos_of_pos_of_lt_pi hp0 (by linarith)
      have sh : 0 ≤ sin h := sin_nonneg_of_nonneg_of_le_pi hh.le (by linarith)
      have key : h * a * sin (a - h) - (a - h) * sin h * sin a < 0 := by
        rw [hb', ha', sin_neg, sin_neg, sin_add]
        have e1 := mul_lt_mul_of_pos_left Q2 (mul_pos hp0 sp)
        have e2 := mul_le_mul_of_nonneg_left Q1 (mul_nonneg hh.le sh)
        nlinarith
      exact mul_pos_of_neg_of_neg hsb key
    · -- `a > 0`, `b < 0`: put `q = -b`
      set q := h - a with hq
      have hq0 : 0 < q := by linarith
      have hql : q < π := by linarith
      have hb' : a - h = -q := by rw [hq]; ring
      have hh' : h = a + q := by rw [hq]; ring
      have hsb : sin (a - h) < 0 := by
        rw [hb', sin_neg]; have := sin_pos_of_pos_of_lt_pi hq0 hql; linarith
      have R1 := sin_mul_cos_lt ha0
      have R2 := mul_cos_le_sin hq0.le hql.le
      have R3 := sin_sq_le_sq ha0.le
      have sq : 0 < sin q := sin_pos_of_pos_of_lt_pi hq0 hql
      have key : h * a * sin (a - h) - (a - h) * sin h * sin a < 0 := by
        rw [hb', sin_neg, hh', sin_add]
        have e1 := mul_lt_mul_of_pos_left R1 (mul_pos hq0 sq)
        have e2 := mul_le_mul_of_nonneg_right R2 (sq_nonneg (sin a))
        have e3 := mul_le_mul_of_nonneg_left R3 sq.le
        nlinarith
      exact mul_pos_of_neg_of_neg hsb key

/-! ### Dirichlet, Fejér and Lagrange sums -/

/-- Dirichlet sum `1 + 2 Σ_{j=1}^{n} cos jy`. -/
noncomputable def D (n : ℕ) (y : ℝ) : ℝ := 1 + 2 * ∑ j ∈ range n, cos ((j + 1 : ℝ) * y)

/-- `N ·` Fejér kernel: `A_n(y) = n + 2 Σ_{j=1}^{n} (n - j) cos jy`. -/
noncomputable def A (n : ℕ) (y : ℝ) : ℝ :=
  n + 2 * ∑ j ∈ range n, ((n : ℝ) - (j + 1)) * cos ((j + 1 : ℝ) * y)

/-- Lagrange sum `Σ_{j=1}^{n} sin jθ`. -/
noncomputable def S (n : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ range n, sin ((j + 1 : ℝ) * θ)

theorem two_cos_mul_one_sub (u y : ℝ) :
    2 * cos u * (1 - cos y) = 2 * cos u - cos (u + y) - cos (u - y) := by
  rw [cos_add, cos_sub]; ring

theorem D_mul (n : ℕ) (y : ℝ) : D n y * (1 - cos y) = cos (n * y) - cos ((n + 1) * y) := by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    have h : D (n + 1) y = D n y + 2 * cos ((n + 1 : ℝ) * y) := by
      simp only [D, sum_range_succ]; ring
    rw [h, add_mul, ih, two_cos_mul_one_sub]
    push_cast
    have e1 : (n + 1 : ℝ) * y + y = (n + 1 + 1) * y := by ring
    have e2 : (n + 1 : ℝ) * y - y = n * y := by ring
    rw [e1, e2]; ring_nf

theorem A_succ (n : ℕ) (y : ℝ) : A (n + 1) y = A n y + D n y := by
  simp only [A, D, sum_range_succ]
  push_cast
  have : ∑ j ∈ range n, ((n + 1 : ℝ) - (j + 1)) * cos ((j + 1 : ℝ) * y) =
      ∑ j ∈ range n, ((n : ℝ) - (j + 1)) * cos ((j + 1 : ℝ) * y) +
        ∑ j ∈ range n, cos ((j + 1 : ℝ) * y) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [this]; ring

theorem A_mul (n : ℕ) (y : ℝ) : A n y * (1 - cos y) = 1 - cos (n * y) := by
  induction n with
  | zero => simp [A]
  | succ n ih => rw [A_succ, add_mul, ih, D_mul]; push_cast; ring

theorem S_mul (n : ℕ) (θ : ℝ) :
    S n θ * (2 * sin (θ / 2)) = cos (θ / 2) - cos ((2 * n + 1) * θ / 2) := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have h : S (n + 1) θ = S n θ + sin ((n + 1 : ℝ) * θ) := by
      simp only [S, sum_range_succ]
    rw [h, add_mul, ih]
    have e : sin ((n + 1 : ℝ) * θ) * (2 * sin (θ / 2)) =
        cos ((2 * n + 1) * θ / 2) - cos ((2 * (n + 1 : ℕ) + 1) * θ / 2) := by
      have e1 : (2 * n + 1 : ℝ) * θ / 2 = (n + 1) * θ - θ / 2 := by ring
      have e2 : (2 * ((n + 1 : ℕ) : ℝ) + 1) * θ / 2 = (n + 1) * θ + θ / 2 := by push_cast; ring
      rw [e1, e2, cos_sub, cos_add]
      ring
    rw [e]; push_cast; ring

/-! ### Sums over the nodes `x_k = 2πk/N` -/

open Complex in
/-- `Σ_k cos(j(θ - 2πk/N)) = 0` for `1 ≤ j < N`. -/
theorem cos_nodes_sum {N j : ℕ} (hN : N ≠ 0) (hj1 : 1 ≤ j) (hjN : j < N) (θ : ℝ) :
    ∑ k ∈ range N, Real.cos (j * (θ - 2 * π * k / N)) = 0 := by
  set ζ : ℂ := exp (2 * π * I / N)
  have hζ : IsPrimitiveRoot ζ N := isPrimitiveRoot_exp N hN
  have hsum := APEX.Quantum.CyclicSpeedLimit.char_sum hζ hN (-(j : ℤ))
  have hnd : ¬ (N : ℤ) ∣ -(j : ℤ) := by
    rw [Int.dvd_neg]; intro h
    have := Int.le_of_dvd (by omega) h; omega
  simp only [hnd, ite_false] at hsum
  have key : ∑ k ∈ range N, exp (((j * (θ - 2 * π * k / N) : ℝ) : ℂ) * I) =
      exp (((j * θ : ℝ) : ℂ) * I) * ∑ k ∈ range N, ζ ^ (-(j : ℤ) * (k : ℤ)) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [hsum, mul_zero] at key
  have := congrArg Complex.re key
  simp only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] at this
  exact this

/-- `Σ_k A_N(θ - x_k) = N²`. -/
theorem A_nodes_sum {N : ℕ} (hN : N ≠ 0) (θ : ℝ) :
    ∑ k ∈ range N, A N (θ - 2 * π * k / N) = (N : ℝ) ^ 2 := by
  simp only [A, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  rw [sum_comm]
  have : ∑ j ∈ range N, ∑ k ∈ range N,
      ((N : ℝ) - (j + 1)) * Real.cos ((j + 1 : ℝ) * (θ - 2 * π * k / N)) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [← mul_sum]
    rcases lt_or_ge (j + 1) N with h | h
    · have := cos_nodes_sum (j := j + 1) hN (by omega) h θ
      push_cast at this
      rw [this, mul_zero]
    · have : j + 1 = N := by have := mem_range.1 hj; omega
      have : ((N : ℝ) - (j + 1)) = 0 := by rw [← this]; push_cast; ring
      rw [this, zero_mul]
  rw [this]; ring

/-- `Σ_k x_k = π (N - 1)`. -/
theorem nodes_sum {N : ℕ} (hN : N ≠ 0) : ∑ k ∈ range N, 2 * π * k / N = π * ((N : ℝ) - 1) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← mul_sum]
  have h := sum_range_id_mul_two N
  have hc : (∑ i ∈ range N, (i : ℝ)) * 2 = N * ((N : ℝ) - 1) := by
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hN)]; simp
    rw [← hcast, ← Nat.cast_mul, ← h]; push_cast; ring
  field_simp
  linarith

open Complex in
theorem exp_two_mul_ne_one {a : ℝ} (ha : Real.sin a ≠ 0) : exp (((2 * a : ℝ) : ℂ) * I) ≠ 1 := by
  intro h
  have h2 : exp (((2 * a : ℝ) : ℂ) * I) = exp ((a : ℂ) * I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hs := two_sin (a : ℂ)
  have hu : exp ((a : ℂ) * I) ≠ 0 := exp_ne_zero _
  rw [neg_mul, Complex.exp_neg] at hs
  apply ha
  have : Complex.sin (a : ℂ) = 0 := by
    have hsq : exp ((a : ℂ) * I) ^ 2 = 1 := h2 ▸ h
    have : (exp ((a : ℂ) * I))⁻¹ = exp ((a : ℂ) * I) :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact hsq)
    rw [this, sub_self, zero_mul] at hs
    linear_combination hs / 2
  exact_mod_cast this

open Complex in
/-- `cot a = i (e^{2ia} + 1)/(e^{2ia} - 1)`. -/
theorem cot_eq_exp {a : ℝ} (ha : Real.sin a ≠ 0) :
    ((Real.cos a / Real.sin a : ℝ) : ℂ) =
      I * (exp (((2 * a : ℝ) : ℂ) * I) + 1) / (exp (((2 * a : ℝ) : ℂ) * I) - 1) := by
  have hne := exp_two_mul_ne_one ha
  have h2 : exp (((2 * a : ℝ) : ℂ) * I) = exp ((a : ℂ) * I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hu : exp ((a : ℂ) * I) ≠ 0 := exp_ne_zero _
  have hc := two_cos (a : ℂ)
  have hs := two_sin (a : ℂ)
  rw [neg_mul, Complex.exp_neg] at hc hs
  have hsa : Complex.sin (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hd : exp (((2 * a : ℝ) : ℂ) * I) - 1 ≠ 0 := sub_ne_zero.2 hne
  rw [Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin, div_eq_div_iff hsa hd]
  rw [h2] at hd ⊢
  set u := exp ((a : ℂ) * I)
  have hcos : Complex.cos a = (u + u⁻¹) / 2 := by linear_combination hc / 2
  have hsin : Complex.sin a = (u⁻¹ - u) * I / 2 := by linear_combination hs / 2
  rw [hcos, hsin]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- `Σ_k 1/(W η^k - 1) = N/(W^N - 1)` for a primitive `N`-th root `η` and `W^N ≠ 1`. -/
theorem sum_inv_sub_one {N : ℕ} (hN : N ≠ 0) {η W : ℂ} (hη : IsPrimitiveRoot η N)
    (hW : W ^ N ≠ 1) :
    ∑ k ∈ range N, 1 / (W * η ^ k - 1) = N / (W ^ N - 1) := by
  have hpow : ∀ k : ℕ, (W * η ^ k) ^ N = W ^ N := fun k => by
    rw [mul_pow, ← pow_mul, mul_comm k N, pow_mul, hη.pow_eq_one, one_pow, mul_one]
  have hne : ∀ k : ℕ, W * η ^ k ≠ 1 := fun k h => hW (by rw [← hpow k, h, one_pow])
  have hWd : W ^ N - 1 ≠ 0 := sub_ne_zero.2 hW
  have hgeom : ∀ k : ℕ, (W ^ N - 1) / (W * η ^ k - 1) =
      ∑ m ∈ range N, W ^ m * (η ^ m) ^ k := fun k => by
    rw [← hpow k, ← geom_sum_eq (hne k)]
    refine sum_congr rfl fun m _ => by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
  have hinner : ∀ m ∈ range N, ∑ k ∈ range N, (η ^ m) ^ k = if m = 0 then (N : ℂ) else 0 := by
    intro m hm
    split_ifs with h0
    · simp [h0]
    · have h1 : η ^ m ≠ 1 := hη.pow_ne_one_of_pos_of_lt h0 (mem_range.1 hm)
      rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hη.pow_eq_one, one_pow, sub_self,
        zero_div]
  have htot : ∑ k ∈ range N, (W ^ N - 1) / (W * η ^ k - 1) = N := by
    simp_rw [hgeom]
    rw [sum_comm]
    simp_rw [← mul_sum]
    rw [sum_congr rfl fun m hm => by rw [hinner m hm]]
    simp [Finset.sum_ite_eq', mem_range, Nat.pos_of_ne_zero hN]
  have : ∑ k ∈ range N, 1 / (W * η ^ k - 1) * (W ^ N - 1) = N := by
    rw [← htot]; exact sum_congr rfl fun k _ => by field_simp
  rw [← sum_mul] at this
  field_simp
  exact this

/-- Off the nodes, no half-angle `a_k = θ/2 - kπ/N` is a multiple of `π`. -/
theorem sin_half_ne {N : ℕ} (hN : N ≠ 0) {θ : ℝ} (hs : Real.sin (N * θ / 2) ≠ 0) (k : ℕ) :
    Real.sin (θ / 2 - k * π / N) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h
  apply hs
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have : (N : ℝ) * θ / 2 = ((N * m + k : ℤ) : ℝ) * π := by
    push_cast
    have : θ / 2 = m * π + k * π / N := by linarith
    rw [show (N : ℝ) * θ / 2 = N * (θ / 2) by ring, this]
    field_simp
  rw [this, Real.sin_int_mul_pi]

open Complex in
/-- `Σ_{k<N} cot(θ/2 - kπ/N) = N cot(Nθ/2)`. -/
theorem cot_nodes_sum {N : ℕ} (hN : N ≠ 0) {θ : ℝ} (hs : Real.sin (N * θ / 2) ≠ 0) :
    ∑ k ∈ range N, Real.cos (θ / 2 - k * π / N) / Real.sin (θ / 2 - k * π / N) =
      N * (Real.cos (N * θ / 2) / Real.sin (N * θ / 2)) := by
  apply Complex.ofReal_injective
  set η : ℂ := (exp (2 * π * I / N))⁻¹
  have hη : IsPrimitiveRoot η N := (isPrimitiveRoot_exp N hN).inv
  set W : ℂ := exp ((θ : ℂ) * I)
  have hw : ∀ k : ℕ, exp (((2 * (θ / 2 - k * π / N)) : ℝ) * I) = W * η ^ k := fun k => by
    simp only [η, W]
    rw [inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  have hV : exp (((2 * (N * θ / 2)) : ℝ) * I) = W ^ N := by
    simp only [W]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hVne : W ^ N ≠ 1 := hV ▸ exp_two_mul_ne_one hs
  have hterm : ∀ k : ℕ, ((Real.cos (θ / 2 - k * π / N) / Real.sin (θ / 2 - k * π / N) : ℝ) : ℂ)
      = I * (1 + 2 * (1 / (W * η ^ k - 1))) := fun k => by
    rw [cot_eq_exp (sin_half_ne hN hs k), hw k]
    have hne : W * η ^ k - 1 ≠ 0 := by
      intro h0
      apply hVne
      have : W * η ^ k = 1 := by linear_combination h0
      rw [← one_pow N, ← this, mul_pow, ← pow_mul, mul_comm k N, pow_mul, hη.pow_eq_one,
        one_pow, mul_one]
    field_simp; ring
  rw [Complex.ofReal_sum, sum_congr rfl fun k _ => hterm k, ← mul_sum, sum_add_distrib,
    ← mul_sum, sum_inv_sub_one hN hη hVne, Complex.ofReal_mul, cot_eq_exp hs, hV]
  have hd : W ^ N - 1 ≠ 0 := sub_ne_zero.2 hVne
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  field_simp
  ring

/-! ### The certificate and the main inequality -/

/-- Vaaler's minorant in node form. -/
noncomputable def cert (N : ℕ) (θ : ℝ) : ℝ :=
  (1 / (N : ℝ) ^ 2) * ∑ k ∈ range N, (2 * π * k / N) * A N (θ - 2 * π * k / N) -
    (2 / N) * S (N - 1) θ

/-- `Γ(a) = -a cot a`. -/
noncomputable def Γ (a : ℝ) : ℝ := -a * (Real.cos a / Real.sin a)

/-- Strict secant inequality in the form used for telescoping. -/
theorem secant_lt {a h : ℝ} (hh : 0 < h) (ha : a < π) (hb : -π < a - h)
    (hsa : Real.sin a ≠ 0) (hsb : Real.sin (a - h) ≠ 0) :
    Real.cos a / Real.sin a + (Γ a - Γ (a - h)) / h < a / Real.sin a ^ 2 := by
  have hc := secant_cleared_pos hh ha hb hsa hsb
  have hid : Real.cos a * Real.sin (a - h) - Real.cos (a - h) * Real.sin a = -Real.sin h := by
    rw [Real.sin_sub, Real.cos_sub]
    linear_combination (-Real.sin h) * (Real.sin_sq_add_cos_sq a)
  have hD : 0 < h * Real.sin a ^ 2 * Real.sin (a - h) ^ 2 := by positivity
  have hX : (a / Real.sin a ^ 2 - (Real.cos a / Real.sin a + (Γ a - Γ (a - h)) / h)) *
      (h * Real.sin a ^ 2 * Real.sin (a - h) ^ 2) =
      Real.sin (a - h) * (h * a * Real.sin (a - h) - (a - h) * Real.sin h * Real.sin a) := by
    unfold Γ
    have hh' : h ≠ 0 := hh.ne'
    field_simp
    linear_combination ((a - h) * Real.sin a) * hid
  have : 0 < a / Real.sin a ^ 2 - (Real.cos a / Real.sin a + (Γ a - Γ (a - h)) / h) := by
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg hD.le
    linarith
  linarith

/-- Secant inequality (non-strict form). -/
theorem secant {a h : ℝ} (hh : 0 < h) (ha : a < π) (hb : -π < a - h)
    (hsa : Real.sin a ≠ 0) (hsb : Real.sin (a - h) ≠ 0) :
    Real.cos a / Real.sin a + (Γ a - Γ (a - h)) / h ≤ a / Real.sin a ^ 2 :=
  (secant_lt hh ha hb hsa hsb).le

theorem cos_N_sub_node {N : ℕ} (hN : N ≠ 0) (θ : ℝ) (k : ℕ) :
    Real.cos (N * (θ - 2 * π * k / N)) = Real.cos (N * θ) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have : (N : ℝ) * (θ - 2 * π * k / N) = N * θ - k * (2 * π) := by field_simp
  rw [this, Real.cos_sub_nat_mul_two_pi]

theorem g_formula {N : ℕ} (hN : N ≠ 0) (θ : ℝ) :
    θ - cert N θ = (1 / (N : ℝ) ^ 2) * ∑ k ∈ range N,
      (θ - 2 * π * k / N) * A N (θ - 2 * π * k / N) + (2 / N) * S (N - 1) θ := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hA := A_nodes_sum hN θ
  have hP : (1 / (N : ℝ) ^ 2) * ∑ k ∈ range N, θ * A N (θ - 2 * π * k / N) = θ := by
    rw [← mul_sum, hA]; field_simp
  have hR : ∑ k ∈ range N, (θ - 2 * π * k / N) * A N (θ - 2 * π * k / N) =
      ∑ k ∈ range N, θ * A N (θ - 2 * π * k / N) -
        ∑ k ∈ range N, (2 * π * k / N) * A N (θ - 2 * π * k / N) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  unfold cert
  rw [hR]
  linear_combination -hP

theorem S_formula {N : ℕ} (hN : N ≠ 0) (θ : ℝ) :
    S (N - 1) θ * (2 * Real.sin (θ / 2)) = Real.cos (θ / 2) - Real.cos (N * θ - θ / 2) := by
  rw [S_mul]
  congr 2
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hN)]; push_cast; ring

/-- At the nodes the certificate touches the diagonal. -/
theorem cert_eq_node {N : ℕ} (hN : N ≠ 0) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 2 * π)
    (hs : Real.sin (N * θ / 2) = 0) : cert N θ = θ := by
  have hpi := pi_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hcosN : Real.cos (N * θ) = 1 := by
    rw [show (N : ℝ) * θ = 2 * (N * θ / 2) by ring, Real.cos_two_mul,
      ← Real.sin_sq_add_cos_sq (N * θ / 2), hs]; ring
  have hsinN : Real.sin (N * θ) = 0 := by
    rw [show (N : ℝ) * θ = 2 * (N * θ / 2) by ring, Real.sin_two_mul, hs]; ring
  have hterm : ∀ k ∈ range N, (θ - 2 * π * k / N) * A N (θ - 2 * π * k / N) = 0 := by
    intro k hk
    have hAm := A_mul N (θ - 2 * π * k / N)
    rw [cos_N_sub_node hN, hcosN, sub_self] at hAm
    have hk' : (k : ℝ) < N := by exact_mod_cast mem_range.1 hk
    have hlo : -(2 * π) < θ - 2 * π * k / N := by
      have : 2 * π * k / N < 2 * π := by rw [div_lt_iff₀ hNr]; nlinarith
      linarith
    have hhi : θ - 2 * π * k / N < 2 * π := by
      have : 0 ≤ 2 * π * k / N := by positivity
      linarith
    by_cases hcy : Real.cos (θ - 2 * π * k / N) = 1
    · rw [(Real.cos_eq_one_iff_of_lt_of_lt hlo hhi).1 hcy, zero_mul]
    · rcases mul_eq_zero.1 hAm with h | h
      · rw [h, mul_zero]
      · exact absurd (by linarith : Real.cos (θ - 2 * π * k / N) = 1) hcy
  have hS0 : S (N - 1) θ = 0 := by
    have hSm := S_formula hN θ
    rw [Real.cos_sub, hcosN, hsinN] at hSm
    by_cases hθ : Real.sin (θ / 2) = 0
    · have hθ0 : θ = 0 := by
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hθ
        have a1 : (0 : ℝ) ≤ m := by
          by_contra hneg; push Not at hneg; nlinarith
        have a2 : (m : ℝ) < 1 := by
          by_contra hneg; push Not at hneg; nlinarith
        have b1 : (0 : ℤ) ≤ m := by exact_mod_cast a1
        have b2 : m < (1 : ℤ) := by exact_mod_cast a2
        have : m = 0 := by omega
        rw [this] at hm; simp at hm; linarith
      simp [S, hθ0]
    · have h2 : S (N - 1) θ * (2 * Real.sin (θ / 2)) = 0 := by rw [hSm]; ring
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd (by linarith : Real.sin (θ / 2) = 0) hθ
  have hg := g_formula hN θ
  rw [sum_eq_zero hterm, hS0] at hg
  linarith

/-- Node case of Vaaler's inequality. -/
theorem cert_le_node {N : ℕ} (hN : N ≠ 0) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 2 * π)
    (hs : Real.sin (N * θ / 2) = 0) : cert N θ ≤ θ :=
  (cert_eq_node hN h0 h1 hs).le

/-- Off the nodes Vaaler's inequality is strict (convexity telescoping). -/
theorem cert_lt_offnode {N : ℕ} (hN : N ≠ 0) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 2 * π)
    (hs : Real.sin (N * θ / 2) ≠ 0) : cert N θ < θ := by
  have hpi := pi_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hθpos : 0 < θ := by
    rcases h0.eq_or_lt with h | h
    · exfalso; apply hs; rw [← h]; simp
    · exact h
  set s := Real.sin (N * θ / 2) with hs_def
  set c := Real.cos (N * θ / 2) with hc_def
  set a : ℕ → ℝ := fun k => θ / 2 - k * π / N with ha_def
  have hsa : ∀ k, Real.sin (a k) ≠ 0 := fun k => sin_half_ne hN hs k
  have hcosN : Real.cos (N * θ) = 1 - 2 * s ^ 2 := by
    rw [show (N : ℝ) * θ = 2 * (N * θ / 2) by ring, Real.cos_two_mul,
      ← Real.sin_sq_add_cos_sq (N * θ / 2)]; ring
  have hsinN : Real.sin (N * θ) = 2 * s * c := by
    rw [show (N : ℝ) * θ = 2 * (N * θ / 2) by ring, Real.sin_two_mul]
  -- each term
  have hterm : ∀ k ∈ range N, (θ - 2 * π * k / N) * A N (θ - 2 * π * k / N) =
      2 * s ^ 2 * (a k / Real.sin (a k) ^ 2) := by
    intro k _
    have hy : θ - 2 * π * k / N = 2 * a k := by simp only [ha_def]; ring
    have hAm := A_mul N (θ - 2 * π * k / N)
    rw [cos_N_sub_node hN, hcosN, hy, Real.cos_two_mul,
      ← Real.sin_sq_add_cos_sq (a k)] at hAm
    have hA : A N (2 * a k) = s ^ 2 / Real.sin (a k) ^ 2 := by
      have hsk := hsa k
      field_simp
      linear_combination hAm / 2
    rw [hy, hA]; field_simp
  -- telescoping
  have hh : 0 < π / N := by positivity
  have hstep : ∀ k ∈ range N, Real.cos (a k) / Real.sin (a k) +
      (Γ (a k) - Γ (a (k + 1))) / (π / N) < a k / Real.sin (a k) ^ 2 := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ N := by
      have := mem_range.1 hk; exact_mod_cast this
    have hak : a (k + 1) = a k - π / N := by simp only [ha_def]; push_cast; ring
    rw [hak]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    apply secant_lt hh
    · simp only [ha_def]
      have : 0 ≤ k * π / N := by positivity
      linarith
    · rw [← hak]; simp only [ha_def]
      have : ((k + 1 : ℕ) : ℝ) * π / N ≤ π := by
        rw [div_le_iff₀ hNr]; push_cast; nlinarith
      linarith
    · exact hsa k
    · rw [← hak]; exact hsa (k + 1)
  have htel := sum_lt_sum_of_nonempty (nonempty_range_iff.2 hN) hstep
  rw [sum_add_distrib, ← sum_div, sum_range_sub' (fun k => Γ (a k))] at htel
  have hcot := cot_nodes_sum hN hs
  have hcot' : ∑ k ∈ range N, Real.cos (a k) / Real.sin (a k) = N * (c / s) := hcot
  rw [hcot'] at htel
  -- `Γ(a_0) - Γ(a_N) = -π cot(θ/2)`
  have hθ2 : Real.sin (θ / 2) ≠ 0 := by
    have := sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ / 2) (by linarith : θ / 2 < π)
    exact this.ne'
  have hΓ : Γ (a 0) - Γ (a N) = -π * (Real.cos (θ / 2) / Real.sin (θ / 2)) := by
    have e0 : a 0 = θ / 2 := by simp [ha_def]
    have eN : a N = θ / 2 - π := by simp only [ha_def]; field_simp
    rw [e0, eN]; unfold Γ
    rw [Real.cos_sub_pi, Real.sin_sub_pi]
    field_simp; ring
  rw [hΓ] at htel
  -- the Lagrange sum
  have hSm := S_formula hN θ
  rw [Real.cos_sub, hcosN, hsinN] at hSm
  have hS : S (N - 1) θ = s ^ 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) - s * c := by
    field_simp; linear_combination hSm / 2
  -- assemble
  have hg := g_formula hN θ
  rw [sum_congr rfl hterm, ← mul_sum, hS] at hg
  have hsum_def : ∑ k ∈ range N, a k / Real.sin (a k) ^ 2 >
      N * (c / s) + -π * (Real.cos (θ / 2) / Real.sin (θ / 2)) / (π / N) := htel
  have hdiv : -π * (Real.cos (θ / 2) / Real.sin (θ / 2)) / (π / N) =
      -(N * (Real.cos (θ / 2) / Real.sin (θ / 2))) := by field_simp
  rw [hdiv] at hsum_def
  have hs2 : 0 < 2 * s ^ 2 / (N : ℝ) ^ 2 := by positivity
  have key := mul_lt_mul_of_pos_left hsum_def hs2
  have hfin : 2 * s ^ 2 / (N : ℝ) ^ 2 * (N * (c / s) + -(N * (Real.cos (θ / 2) /
      Real.sin (θ / 2)))) + 2 / N * (s ^ 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) - s * c) = 0 := by
    field_simp; ring
  have : θ - cert N θ = 2 * s ^ 2 / (N : ℝ) ^ 2 * ∑ k ∈ range N, a k / Real.sin (a k) ^ 2 +
      2 / N * (s ^ 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) - s * c) := by
    rw [hg]; ring
  linarith

/-- Off-node case of Vaaler's inequality (non-strict form). -/
theorem cert_le_offnode {N : ℕ} (hN : N ≠ 0) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 2 * π)
    (hs : Real.sin (N * θ / 2) ≠ 0) : cert N θ ≤ θ :=
  (cert_lt_offnode hN h0 h1 hs).le

/-- **Vaaler's inequality** (finite proof): `cert N θ ≤ θ` on `[0, 2π)`. -/
theorem cert_le {N : ℕ} (hN : N ≠ 0) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 2 * π) :
    cert N θ ≤ θ := by
  by_cases hs : Real.sin (N * θ / 2) = 0
  · exact cert_le_node hN h0 h1 hs
  · exact cert_le_offnode hN h0 h1 hs

/-! ### Periodic extension, moments, and the speed limit -/

theorem A_periodic (n m : ℕ) (y : ℝ) : A n (y - m * (2 * π)) = A n y := by
  unfold A
  have hs : ∑ j ∈ range n, ((n : ℝ) - (j + 1)) * Real.cos ((j + 1 : ℝ) * (y - m * (2 * π))) =
      ∑ j ∈ range n, ((n : ℝ) - (j + 1)) * Real.cos ((j + 1 : ℝ) * y) := by
    refine sum_congr rfl fun j _ => ?_
    have : (j + 1 : ℝ) * (y - m * (2 * π)) = (j + 1) * y - ((j + 1) * m : ℕ) * (2 * π) := by
      push_cast; ring
    rw [this, Real.cos_sub_nat_mul_two_pi]
  rw [hs]

theorem S_periodic (n m : ℕ) (θ : ℝ) : S n (θ - m * (2 * π)) = S n θ := by
  unfold S
  refine sum_congr rfl fun j _ => ?_
  have : (j + 1 : ℝ) * (θ - m * (2 * π)) = (j + 1) * θ - ((j + 1) * m : ℕ) * (2 * π) := by
    push_cast; ring
  rw [this, Real.sin_sub_nat_mul_two_pi]

theorem cert_periodic (N m : ℕ) (θ : ℝ) : cert N (θ - m * (2 * π)) = cert N θ := by
  unfold cert
  have hs : ∑ k ∈ range N, (2 * π * k / N) * A N (θ - m * (2 * π) - 2 * π * k / N) =
      ∑ k ∈ range N, (2 * π * k / N) * A N (θ - 2 * π * k / N) := by
    refine sum_congr rfl fun k _ => ?_
    rw [show θ - m * (2 * π) - 2 * π * k / N = (θ - 2 * π * k / N) - m * (2 * π) by ring,
      A_periodic]
  rw [S_periodic, hs]

/-- Vaaler's inequality on the whole half-line. -/
theorem cert_le_all {N : ℕ} (hN : N ≠ 0) {θ : ℝ} (h0 : 0 ≤ θ) : cert N θ ≤ θ := by
  have h2π : 0 < 2 * π := by positivity
  set m := ⌊θ / (2 * π)⌋₊
  have hm1 : (m : ℝ) ≤ θ / (2 * π) := Nat.floor_le (div_nonneg h0 h2π.le)
  have hm2 : θ / (2 * π) < m + 1 := Nat.lt_floor_add_one _
  have e1 : (m : ℝ) * (2 * π) ≤ θ := by rwa [le_div_iff₀ h2π] at hm1
  have e2 : θ < (m + 1) * (2 * π) := by rwa [div_lt_iff₀ h2π] at hm2
  have hy := cert_le hN (θ := θ - m * (2 * π)) (by linarith) (by linarith)
  rw [cert_periodic] at hy
  have : 0 ≤ (m : ℝ) * (2 * π) := by positivity
  linarith

/-- Moment property: if the first `N - 1` Fourier moments of `(p, θ)` vanish, the
certificate averages to `π (N - 1)/N`. -/
theorem cert_moment {ι : Type*} (t : Finset ι) {N : ℕ} (hN : N ≠ 0) (p θ : ι → ℝ)
    (hsum : ∑ m ∈ t, p m = 1)
    (hcos : ∀ j : ℕ, 1 ≤ j → j < N → ∑ m ∈ t, p m * Real.cos (j * θ m) = 0)
    (hsin : ∀ j : ℕ, 1 ≤ j → j < N → ∑ m ∈ t, p m * Real.sin (j * θ m) = 0) :
    ∑ m ∈ t, p m * cert N (θ m) = π * ((N : ℝ) - 1) / N := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  -- averaged Fejér term
  have hA : ∀ k : ℕ, ∑ m ∈ t, p m * A N (θ m - 2 * π * k / N) = N := by
    intro k
    simp only [A, mul_add, sum_add_distrib, mul_sum]
    rw [← sum_mul, hsum, one_mul]
    rw [sum_comm]
    have : ∑ j ∈ range N, ∑ m ∈ t, p m * (2 * (((N : ℝ) - (j + 1)) *
        Real.cos ((j + 1 : ℝ) * (θ m - 2 * π * k / N)))) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hj' := mem_range.1 hj
      have hexp : ∀ m ∈ t, p m * (2 * (((N : ℝ) - (j + 1)) *
          Real.cos ((j + 1 : ℝ) * (θ m - 2 * π * k / N)))) =
          2 * ((N : ℝ) - (j + 1)) * (Real.cos ((j + 1 : ℝ) * (2 * π * k / N)) *
            (p m * Real.cos ((j + 1 : ℕ) * θ m)) +
            Real.sin ((j + 1 : ℝ) * (2 * π * k / N)) * (p m * Real.sin ((j + 1 : ℕ) * θ m))) := by
        intro m _
        rw [show (j + 1 : ℝ) * (θ m - 2 * π * k / N) =
          (j + 1 : ℝ) * θ m - (j + 1 : ℝ) * (2 * π * k / N) by ring, Real.cos_sub]
        push_cast; ring
      rw [sum_congr rfl hexp, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
      rcases lt_or_ge (j + 1) N with h | h
      · rw [hcos (j + 1) (by omega) h, hsin (j + 1) (by omega) h]; ring
      · have : ((N : ℝ) - (j + 1)) = 0 := by
          have : j + 1 = N := by omega
          rw [← this]; push_cast; ring
        rw [this]; ring
    rw [this]; ring
  have hS : ∑ m ∈ t, p m * S (N - 1) (θ m) = 0 := by
    simp only [S, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j hj => ?_
    have hj' := mem_range.1 hj
    have := hsin (j + 1) (by omega) (by omega)
    push_cast at this
    exact this
  unfold cert
  simp only [mul_sub, sum_sub_distrib]
  have h1 : ∑ m ∈ t, p m * (1 / (N : ℝ) ^ 2 * ∑ k ∈ range N,
      2 * π * k / N * A N (θ m - 2 * π * k / N)) =
      1 / (N : ℝ) ^ 2 * ∑ k ∈ range N, 2 * π * k / N *
        ∑ m ∈ t, p m * A N (θ m - 2 * π * k / N) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun m _ => by ring
  have h2 : ∑ m ∈ t, p m * (2 / N * S (N - 1) (θ m)) = 2 / N * ∑ m ∈ t, p m * S (N - 1) (θ m) := by
    rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
  rw [h1, h2, hS, sum_congr rfl fun k _ => by rw [hA k]]
  rw [← sum_mul, nodes_sum hN]
  field_simp
  ring

/-- **`N`-step quantum speed limit for arbitrary spectra (unconditional).**
If the survival amplitude `Σ_k p_k e^{-i E_k j τ}` vanishes for `j = 1, …, N-1`
(`N` mutually orthogonal states at equal steps `τ`), with `p` a probability vector and
`E ≥ 0`, then `τ ⟨E⟩ ≥ π (N - 1)/N` (`ħ = 1`). -/
theorem nstep_speed_limit {ι : Type*} (t : Finset ι) {N : ℕ} (hN : N ≠ 0)
    (p E : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hp : ∀ k ∈ t, 0 ≤ p k) (hsum : ∑ k ∈ t, p k = 1) (hE : ∀ k ∈ t, 0 ≤ E k)
    (horth : ∀ j : ℕ, 1 ≤ j → j < N →
      ∑ k ∈ t, (p k : ℂ) * Complex.exp (((-(j * (E k * τ)) : ℝ) : ℂ) * Complex.I) = 0) :
    π * ((N : ℝ) - 1) / N ≤ τ * ∑ k ∈ t, p k * E k := by
  have hcos : ∀ j : ℕ, 1 ≤ j → j < N → ∑ k ∈ t, p k * Real.cos (j * (E k * τ)) = 0 := by
    intro j hj1 hjN
    have h := congrArg Complex.re (horth j hj1 hjN)
    simpa only [Complex.re_sum, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg, Complex.zero_re] using h
  have hsin : ∀ j : ℕ, 1 ≤ j → j < N → ∑ k ∈ t, p k * Real.sin (j * (E k * τ)) = 0 := by
    intro j hj1 hjN
    have h := congrArg Complex.im (horth j hj1 hjN)
    simpa only [Complex.im_sum, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      Real.sin_neg, Complex.zero_im, mul_neg, sum_neg_distrib, neg_eq_zero] using h
  have hmom := cert_moment t hN p (fun k => E k * τ) hsum hcos hsin
  have hle : ∑ k ∈ t, p k * cert N (E k * τ) ≤ ∑ k ∈ t, p k * (E k * τ) :=
    sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      (cert_le_all hN (mul_nonneg (hE k hk) hτ)) (hp k hk)
  have : ∑ k ∈ t, p k * (E k * τ) = τ * ∑ k ∈ t, p k * E k := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  linarith

end APEX.Quantum.VaalerProof
