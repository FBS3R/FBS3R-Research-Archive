import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# Crystallographic restriction in `GL(2, ℤ)` (APEX-TOP-1)

**Status: KNOWN_RESULT (classical), formalized here.** The crystallographic restriction says that
a finite-order automorphism of a rank-2 lattice has order `1, 2, 3, 4` or `6`.

Physical role (cosmic topology). The ten closed flat 3-manifolds (the Euclidean space forms
`E1 … E10`, Hantzsche–Wendt 1935) are quotients `ℝ³/Γ` with `Γ` a torsion-free crystallographic
group. The orientable ones `E2 … E5` are the half-, quarter-, third- and sixth-turn spaces:
a screw motion whose rotation part acts on a rank-2 sublattice of translations. That the only
possible twists are by `1/2, 1/4, 1/3, 1/6` of a turn is exactly the statement proved here.
The full classification of the ten space forms is **not** formalized (literature only).

## Main results
* `cayley_hamilton_two`: `A² = (tr A) A − (det A) 1` over `ℤ`.
* `pow_succ_eq`: `A^(k+1) = P(k+1) A − det A · P(k) · 1`, with the Chebyshev-type sequence `P`.
* `crystallographic_restriction`: if `A : Matrix (Fin 2) (Fin 2) ℤ` and `A ^ n = 1` with `n ≥ 1`,
  then `A ^ 4 = 1 ∨ A ^ 6 = 1`; i.e. the order of `A` lies in `{1,2,3,4,6}`.
* `order_three_witness`, `order_four_witness`, `order_six_witness` (+ non-triviality of the lower
  powers): every order `1,2,3,4,6` occurs, so the restriction is sharp.

No `sorry`, no `native_decide`, no custom axioms.
-/

namespace APEX.Topology.Crystallographic

open Matrix

abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ

theorem cayley_hamilton_two (A : M2) :
    A * A = A.trace • A - A.det • (1 : M2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;> simp <;> ring

/-- `P t d` : `P 0 = 0`, `P 1 = 1`, `P (k+2) = t P (k+1) − d P k`. -/
def P (t d : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => t * P t d (k + 1) - d * P t d k

theorem pow_succ_eq (A : M2) (k : ℕ) :
    A ^ (k + 1) = P A.trace A.det (k + 1) • A - (A.det * P A.trace A.det k) • (1 : M2) := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [pow_succ, ih, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, cayley_hamilton_two,
      smul_sub, smul_smul, smul_smul]
    show _ = (A.trace * P A.trace A.det (k + 1) - A.det * P A.trace A.det k) • A - _
    rw [sub_smul, mul_comm (P _ _ (k + 1)) A.trace, mul_comm (P _ _ (k + 1)) A.det]
    abel

/-- Reflection symmetry `P (−t) d k = (−1)^(k+1) P t d k`. -/
theorem P_neg (t d : ℤ) : ∀ k, P (-t) d k = (-1) ^ (k + 1) * P t d k
  | 0 => by simp [P]
  | 1 => by simp [P]
  | k + 2 => by
    simp only [P]
    rw [P_neg t d (k + 1), P_neg t d k]
    ring

/-- `d = 1`, `t ≥ 2`: `P` is strictly increasing and non-negative. -/
theorem P_grow_one (t : ℤ) (ht : 2 ≤ t) : ∀ k, 0 ≤ P t 1 k ∧ P t 1 k + 1 ≤ P t 1 (k + 1)
  | 0 => by simp [P]
  | k + 1 => by
    obtain ⟨h0, h1⟩ := P_grow_one t ht k
    refine ⟨by linarith, ?_⟩
    show P t 1 (k + 1) + 1 ≤ t * P t 1 (k + 1) - 1 * P t 1 k
    nlinarith

/-- `d = −1`, `t ≥ 1`: `P` is non-decreasing and positive from `k = 1`. -/
theorem P_grow_neg_one (t : ℤ) (ht : 1 ≤ t) : ∀ k, 0 ≤ P t (-1) k ∧ 1 ≤ P t (-1) (k + 1) ∧
    P t (-1) k ≤ P t (-1) (k + 1)
  | 0 => by simp [P]
  | k + 1 => by
    obtain ⟨h0, h1, h2⟩ := P_grow_neg_one t ht k
    refine ⟨by linarith, ?_, ?_⟩ <;>
    · show _ ≤ t * P t (-1) (k + 1) - (-1) * P t (-1) k
      nlinarith

theorem P_ne_zero_one (t : ℤ) (ht : 2 ≤ |t|) (n : ℕ) (hn : 1 ≤ n) : P t 1 n ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases le_abs'.mp ht with h | h
  · rw [show t = -(-t) by ring, P_neg]
    have := P_grow_one (-t) (by linarith) m
    have hp : P (-t) 1 (m + 1) ≠ 0 := by linarith [this.1, this.2]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hp
  · have := P_grow_one t h m
    linarith [this.1, this.2]

theorem P_ne_zero_neg_one (t : ℤ) (ht : 1 ≤ |t|) (n : ℕ) (hn : 1 ≤ n) : P t (-1) n ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases le_abs'.mp ht with h | h
  · rw [show t = -(-t) by ring, P_neg]
    have := P_grow_neg_one (-t) (by linarith) m
    have hp : P (-t) (-1) (m + 1) ≠ 0 := by linarith [this.2.1]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hp
  · have := P_grow_neg_one t h m
    linarith [this.2.1]

/-- An integer whose `n`-th power is `1` (`n ≥ 1`) is `±1`. -/
theorem int_eq_pm_one_of_pow (a : ℤ) (n : ℕ) (hn : 1 ≤ n) (h : a ^ n = 1) : a = 1 ∨ a = -1 := by
  have h1 : |a| ^ n = 1 := by rw [← abs_pow, h, abs_one]
  have h2 : |a| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg a) (by omega)).mp h1
  rcases abs_eq (zero_le_one) |>.mp h2 with h | h <;> simp [h]

/-- **Crystallographic restriction.** A finite-order element of `GL(2, ℤ)` has order dividing
`4` or `6`, i.e. order `1, 2, 3, 4` or `6`. -/
theorem crystallographic_restriction (A : M2) (n : ℕ) (hn : 1 ≤ n) (h : A ^ n = 1) :
    A ^ 4 = 1 ∨ A ^ 6 = 1 := by
  set t := A.trace with ht
  set d := A.det with hd
  -- `det A = ±1`
  have hdet : d ^ n = 1 := by rw [hd, ← Matrix.det_pow, h, Matrix.det_one]
  have hd' := int_eq_pm_one_of_pow d n hn hdet
  have hCH := cayley_hamilton_two A
  rw [← ht, ← hd] at hCH
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpow := pow_succ_eq A m
  rw [← ht, ← hd, h] at hpow
  -- entries of `1 = P(m+1) A − d P(m) 1`
  have e01 := congrFun (congrFun hpow 0) 1
  have e10 := congrFun (congrFun hpow 1) 0
  have e00 := congrFun (congrFun hpow 0) 0
  have e11 := congrFun (congrFun hpow 1) 1
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at e01 e10 e00 e11
  simp at e01 e10 e00 e11
  by_cases hp : P t d (m + 1) = 0
  · -- non-scalar branch: the trace/determinant pair is one of finitely many
    rcases hd' with hd1 | hd1
    · rw [hd1] at hp hCH
      have : |t| < 2 := by
        by_contra hc; exact P_ne_zero_one t (by linarith) (m + 1) (by omega) hp
      have : t = -1 ∨ t = 0 ∨ t = 1 := by rw [abs_lt] at this; omega
      rcases this with h' | h' | h' <;> rw [h'] at hCH
      · -- `A² = −A − 1`, so `A³ = 1`
        right
        have h3 : A ^ 3 = 1 := by
          have : A ^ 3 = A * (A * A) := by rw [pow_succ', pow_two]
          rw [this, hCH]; simp only [mul_sub, mul_smul_comm, mul_one]
          rw [hCH]; simp only [smul_sub, smul_smul, neg_smul, one_smul, neg_neg, mul_neg, mul_one, zero_smul, sub_zero, smul_neg] <;> abel
        rw [show 6 = 3 * 2 by rfl, pow_mul, h3, one_pow]
      · left
        have h2 : A ^ 2 = -1 := by rw [pow_two, hCH]; simp only [smul_sub, smul_smul, neg_smul, one_smul, neg_neg, mul_neg, mul_one, zero_smul, sub_zero, smul_neg] <;> abel
        rw [show 4 = 2 * 2 by rfl, pow_mul, h2]; simp
      · right
        have h3 : A ^ 3 = -1 := by
          have : A ^ 3 = A * (A * A) := by rw [pow_succ', pow_two]
          rw [this, hCH]; simp only [mul_sub, mul_smul_comm, mul_one]
          rw [hCH]; simp only [smul_sub, smul_smul, neg_smul, one_smul, neg_neg, mul_neg, mul_one, zero_smul, sub_zero, smul_neg] <;> abel
        rw [show 6 = 3 * 2 by rfl, pow_mul, h3]; simp
    · rw [hd1] at hp hCH
      have : |t| < 1 := by
        by_contra hc; exact P_ne_zero_neg_one t (by linarith) (m + 1) (by omega) hp
      have : t = 0 := by rw [abs_lt] at this; omega
      rw [this] at hCH
      left
      have h2 : A ^ 2 = 1 := by rw [pow_two, hCH]; simp only [smul_sub, smul_smul, neg_smul, one_smul, neg_neg, mul_neg, mul_one, zero_smul, sub_zero, smul_neg] <;> abel
      rw [show 4 = 2 * 2 by rfl, pow_mul, h2, one_pow]
  · -- scalar branch: `A = a • 1` with `a = ±1`
    have h01 : A 0 1 = 0 := e01.resolve_left hp
    have h10 : A 1 0 = 0 := e10.resolve_left hp
    have h0011 : A 0 0 = A 1 1 := by
      have : P t d (m + 1) * (A 0 0 - A 1 1) = 0 := by linear_combination e11 - e00
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hp
      · linarith
    have hA : A = A 0 0 • (1 : M2) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h0011]
    have ha : A 0 0 ^ (m + 1) = 1 := by
      have := congrFun (congrFun h 0) 0
      rw [hA, smul_pow, one_pow] at this
      simpa using this
    left
    rcases int_eq_pm_one_of_pow _ _ (by omega) ha with h' | h' <;>
      rw [hA, smul_pow, one_pow, h'] <;> norm_num

/-! ## Sharpness: every order in `{1,2,3,4,6}` occurs -/

/-- Third-turn generator. -/
def R3 : M2 := !![0, -1; 1, -1]
/-- Quarter-turn generator. -/
def R4 : M2 := !![0, -1; 1, 0]
/-- Sixth-turn generator. -/
def R6 : M2 := !![1, -1; 1, 0]

theorem order_two_witness : (-1 : M2) ^ 2 = 1 ∧ (-1 : M2) ≠ 1 := by
  refine ⟨by simp, fun h => ?_⟩
  have := congrFun (congrFun h 0) 0
  simp at this

theorem order_three_witness : R3 ^ 3 = 1 ∧ R3 ≠ 1 := by
  refine ⟨?_, fun h => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [R3, pow_succ]
  · have := congrFun (congrFun h 0) 0; simp [R3] at this

theorem order_four_witness : R4 ^ 4 = 1 ∧ R4 ^ 2 ≠ 1 := by
  refine ⟨?_, fun h => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [R4, pow_succ]
  · have := congrFun (congrFun h 0) 0; simp [R4, pow_succ] at this

theorem order_six_witness : R6 ^ 6 = 1 ∧ R6 ^ 2 ≠ 1 ∧ R6 ^ 3 ≠ 1 := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [R6, pow_succ]
  · have := congrFun (congrFun h 0) 0; simp [R6, pow_succ] at this
  · have := congrFun (congrFun h 0) 0; simp [R6, pow_succ] at this

/-- No element of `GL(2,ℤ)` has order `5`, `8`, `12`, … : e.g. `A ^ 5 = 1 → A = 1`. -/
theorem no_order_five (A : M2) (h : A ^ 5 = 1) : A = 1 := by
  rcases crystallographic_restriction A 5 (by norm_num) h with h' | h'
  · rw [pow_succ, h', one_mul] at h; exact h
  · rw [pow_succ, h, one_mul] at h'; exact h'

end APEX.Topology.Crystallographic
