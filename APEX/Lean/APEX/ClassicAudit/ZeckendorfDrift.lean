import APEX.Collatz.Zeckendorf
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Two-sided Zeckendorf-height drift of the Collatz map

Extends the local theory of the preprint "Zeckendorf–φ Bounds for the Collatz Map"
(2025-09-28), which proves only upper bounds.  Here `h = APEX.Collatz.fibHeight`.

* `halve_bounds`: for `n ≥ 2`, `h(n/2) + 1 ≤ h(n) ≤ h(n/2) + 2` (floor division).
* `halve_exact`: for even `n ≥ 2` with `h(n) = k`, `h(n/2) = k - 1 ↔ 2 F_{k-1} ≤ n`.
* `two_pow_mul_bounds`: for `t ≥ 1`, `h(t) + j ≤ h(2^j t) ≤ h(t) + 2j`.
* `superstep_two_sided`: if `3n + 1 = 2^m t` (`n ≥ 1`), then
  `h(n) + 2 ≤ h(t) + 2m` and `h(t) + m ≤ h(n) + 3`, i.e.
  `2 - 2m ≤ h(t) - h(n) ≤ 3 - m`.
* `fibHeight_log_comparison`: for `x ≥ 1`, `h(x) - 2 ≤ log_φ x < h(x)`.  The Zeckendorf height
  is the logarithm up to a bounded error, so every Zeckendorf-height Lyapunov argument is a
  logarithmic one with a bounded correction; such corrections are ruled out by
  `APEX.Collatz.no_bounded_log_correction_gt_one`.  The height method cannot see more than
  the classical `log` drift.
-/

namespace APEX.ClassicAudit.ZeckendorfDrift

open Nat APEX.Collatz

lemma le_fibHeight_of_fib_le {j x : ℕ} (h : fib j ≤ x) : j ≤ fibHeight x := by
  by_contra hc
  have := Nat.fib_mono (show fibHeight x + 1 ≤ j by omega)
  have := lt_fib_fibHeight_succ x
  omega

lemma fibHeight_lt_of_lt_fib {k x : ℕ} (h : x < fib k) : fibHeight x < k := by
  by_contra hc
  have := Nat.fib_mono (show k ≤ fibHeight x by omega)
  have := fib_fibHeight_le x
  omega

/-- Halving lowers the Zeckendorf height by 1 or 2. -/
theorem halve_bounds {n : ℕ} (hn : 2 ≤ n) :
    fibHeight (n / 2) + 1 ≤ fibHeight n ∧ fibHeight n ≤ fibHeight (n / 2) + 2 := by
  have h1 := fib_fibHeight_le n
  have h2 := lt_fib_fibHeight_succ n
  have hk2 := two_le_fibHeight (n := n) (by omega)
  generalize hk : fibHeight n = k at h1 h2 hk2 ⊢
  constructor
  · -- `n/2 < F_k`
    have hs := fib_succ_le_two_mul (k := k) (by omega)
    have : n / 2 < fib k := by omega
    have := fibHeight_lt_of_lt_fib this
    omega
  · -- `F_{k-2} ≤ n/2`
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have e : fib (j + 2) = fib j + fib (j + 1) := Nat.fib_add_two
    have m : fib j ≤ fib (j + 1) := Nat.fib_le_fib_succ
    have : fib j ≤ n / 2 := by omega
    have := le_fibHeight_of_fib_le this
    omega

/-- Exact halving law for even `n`. -/
theorem halve_exact {n : ℕ} (hn : 2 ≤ n) (he : 2 ∣ n) :
    fibHeight (n / 2) + 1 = fibHeight n ↔ 2 * fib (fibHeight n - 1) ≤ n := by
  obtain ⟨hl, hu⟩ := halve_bounds hn
  have hk2 := two_le_fibHeight (n := n) (by omega)
  constructor
  · intro h
    have := fib_fibHeight_le (n / 2)
    rw [show fibHeight (n / 2) = fibHeight n - 1 by omega] at this
    omega
  · intro h
    have : fib (fibHeight n - 1) ≤ n / 2 := by omega
    have := le_fibHeight_of_fib_le this
    omega

/-- `j` halvings of `2^j t` lower the height by between `j` and `2j`. -/
theorem two_pow_mul_bounds {t : ℕ} (ht : 1 ≤ t) (j : ℕ) :
    fibHeight t + j ≤ fibHeight (2 ^ j * t) ∧ fibHeight (2 ^ j * t) ≤ fibHeight t + 2 * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpos : 1 ≤ 2 ^ j * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e : 2 ^ (j + 1) * t / 2 = 2 ^ j * t := by
      rw [pow_succ]; rw [show 2 ^ j * 2 * t = 2 * (2 ^ j * t) by ring]; omega
    obtain ⟨a, b⟩ := halve_bounds (n := 2 ^ (j + 1) * t) (by rw [pow_succ]; nlinarith)
    rw [e] at a b
    omega

/-- **Two-sided superstep drift.** If `3n + 1 = 2^m t` with `n ≥ 1`, then
`2 - 2m ≤ h(t) - h(n) ≤ 3 - m`. -/
theorem superstep_two_sided {n m t : ℕ} (hn : 1 ≤ n) (h : 3 * n + 1 = 2 ^ m * t) :
    fibHeight n + 2 ≤ fibHeight t + 2 * m ∧ fibHeight t + m ≤ fibHeight n + 3 := by
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, mul_zero] at h; omega
    · exact h0
  obtain ⟨g1, g2⟩ := fibHeight_three_mul_add_one hn
  obtain ⟨b1, b2⟩ := two_pow_mul_bounds ht m
  rw [← h] at b1 b2
  omega

/-- Applied to the Syracuse map `T`: `h(T n) + m ≤ h(n) + 3` and `h(n) + 2 ≤ h(T n) + 2m`
whenever `3n+1 = 2^m · T n`. -/
theorem syracuse_two_sided {n m : ℕ} (hn : 1 ≤ n) (h : 3 * n + 1 = 2 ^ m * T n) :
    fibHeight n + 2 ≤ fibHeight (T n) + 2 * m ∧ fibHeight (T n) + m ≤ fibHeight n + 3 :=
  superstep_two_sided hn h


open Real in
lemma phi_pow_le_fib : ∀ k : ℕ, goldenRatio ^ k ≤ (fib (k + 2) : ℝ) ∧
    goldenRatio ^ (k + 1) ≤ (fib (k + 3) : ℝ)
  | 0 => by
    refine ⟨by simp [Nat.fib_two], ?_⟩
    have : (fib 3 : ℝ) = 2 := by norm_num [Nat.fib_add_two]
    rw [this, pow_one]; exact goldenRatio_lt_two.le
  | k + 1 => by
    obtain ⟨a, b⟩ := phi_pow_le_fib k
    refine ⟨b, ?_⟩
    have e : (fib (k + 1 + 3) : ℝ) = fib (k + 2) + fib (k + 3) := by
      rw [show k + 1 + 3 = (k + 2) + 2 by ring, Nat.fib_add_two]; push_cast; ring_nf
    have g : goldenRatio ^ (k + 1 + 1) = goldenRatio ^ k + goldenRatio ^ (k + 1) := by
      rw [pow_succ, pow_succ, mul_assoc, ← sq, goldenRatio_sq]; ring
    rw [e, g]; linarith

open Real in
lemma fib_le_phi_pow : ∀ k : ℕ, (fib (k + 1) : ℝ) ≤ goldenRatio ^ k ∧
    (fib (k + 2) : ℝ) ≤ goldenRatio ^ (k + 1)
  | 0 => by
    refine ⟨by simp, ?_⟩
    rw [Nat.fib_two, pow_one]; push_cast; exact one_lt_goldenRatio.le
  | k + 1 => by
    obtain ⟨a, b⟩ := fib_le_phi_pow k
    refine ⟨b, ?_⟩
    have e : (fib (k + 1 + 2) : ℝ) = fib (k + 1) + fib (k + 2) := by
      rw [show k + 1 + 2 = (k + 1) + 2 by ring, Nat.fib_add_two]; push_cast; ring_nf
    have g : goldenRatio ^ (k + 1 + 1) = goldenRatio ^ k + goldenRatio ^ (k + 1) := by
      rw [pow_succ, pow_succ, mul_assoc, ← sq, goldenRatio_sq]; ring
    rw [e, g]; linarith

open Real in
/-- **The Zeckendorf height is `log_φ` up to an error in `[0, 2)`.** -/
theorem fibHeight_log_comparison {x : ℕ} (hx : 1 ≤ x) :
    (fibHeight x : ℝ) - 2 ≤ logb goldenRatio x ∧ logb goldenRatio x < fibHeight x := by
  have hk2 := two_le_fibHeight hx
  obtain ⟨j, hj⟩ : ∃ j, fibHeight x = j + 2 := ⟨fibHeight x - 2, by omega⟩
  have h1 := fib_fibHeight_le x
  have h2 := lt_fib_fibHeight_succ x
  rw [hj] at h1 h2
  have hb : 1 < goldenRatio := one_lt_goldenRatio
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  have lo : goldenRatio ^ j ≤ (x : ℝ) :=
    (phi_pow_le_fib j).1.trans (by exact_mod_cast h1)
  have hi : (x : ℝ) < goldenRatio ^ (j + 2) := by
    have := (fib_le_phi_pow (j + 2)).1
    have h2' : (x : ℝ) < fib (j + 2 + 1) := by exact_mod_cast h2
    linarith
  rw [hj]; push_cast
  constructor
  · have := (Real.le_logb_iff_rpow_le hb hxpos).mpr (by rw [Real.rpow_natCast]; exact lo)
    linarith
  · have := (Real.logb_lt_iff_lt_rpow hb hxpos).mpr (by rw [Real.rpow_natCast]; exact hi)
    push_cast at this; linarith

end APEX.ClassicAudit.ZeckendorfDrift
