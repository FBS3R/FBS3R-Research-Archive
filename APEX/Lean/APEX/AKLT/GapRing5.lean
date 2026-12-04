import APEX.AKLT.GapRing
import APEX.AKLT.GapLocal5

/-!
# Sharper uniform gap of the periodic AKLT chain (Knabe with `n = 5`)

Knabe's abstract inequality (`APEX.AKLT.Gap.knabe`) with blocks of four consecutive bonds
(`r = 4`, `s = 3`) and the certified local gap `h₅² ≥ (2/5) h₅` (`local_gap5`) give
`3 H² ≥ (4·(2/5) − 1) H`, i.e.

* `ring_gap5`: for every `N ≥ 7`, `(1/5)·⟨ψ, Hψ⟩ ≤ ⟨Hψ, Hψ⟩` for the periodic AKLT Hamiltonian;
* `ring_spectrum5`: every eigenvalue `E` of `Hring N`, `N ≥ 7`, is `0` or `≥ 1/5`.

(`N ≥ 7` makes the offsets `0, ±1, ±2, ±3` pairwise distinct mod `N`.)
-/

set_option linter.unusedSimpArgs false

namespace APEX.AKLT.Gap

open APEX.AKLT.Chain BigOperators Fin.CommRing

variable {N : ℕ} [NeZero N]

section Facts7
variable (hN : 7 ≤ N)
include hN

lemma c7_ne (k : ℕ) (h0 : 0 < k) (hk : k ≤ 6) : ((k : ℕ) : Fin N) ≠ 0 :=
  natc_ne_zero k h0 (by omega)
lemma c1 : (1 : Fin N) ≠ 0 := by simpa using c7_ne hN 1 (by norm_num) (by norm_num)
lemma c2 : (2 : Fin N) ≠ 0 := by simpa using c7_ne hN 2 (by norm_num) (by norm_num)
lemma c3 : (3 : Fin N) ≠ 0 := by simpa using c7_ne hN 3 (by norm_num) (by norm_num)
lemma c4 : (4 : Fin N) ≠ 0 := by simpa using c7_ne hN 4 (by norm_num) (by norm_num)
lemma c5 : (5 : Fin N) ≠ 0 := by simpa using c7_ne hN 5 (by norm_num) (by norm_num)
lemma c6 : (6 : Fin N) ≠ 0 := by simpa using c7_ne hN 6 (by norm_num) (by norm_num)

local macro "fin_ne" : tactic => `(tactic| (intro h; first
  | exact c1 ‹_› (by linear_combination h) | exact c1 ‹_› (by linear_combination -h)
  | exact c2 ‹_› (by linear_combination h) | exact c2 ‹_› (by linear_combination -h)
  | exact c3 ‹_› (by linear_combination h) | exact c3 ‹_› (by linear_combination -h)
  | exact c4 ‹_› (by linear_combination h) | exact c4 ‹_› (by linear_combination -h)
  | exact c5 ‹_› (by linear_combination h) | exact c5 ‹_› (by linear_combination -h)
  | exact c6 ‹_› (by linear_combination h) | exact c6 ‹_› (by linear_combination -h)))

lemma n7_z_p1 : (0 : Fin N) ≠ 1 := by fin_ne
lemma n7_z_m1 : (0 : Fin N) ≠ -1 := by fin_ne
lemma n7_z_p2 : (0 : Fin N) ≠ 2 := by fin_ne
lemma n7_z_m2 : (0 : Fin N) ≠ -2 := by fin_ne
lemma n7_z_p3 : (0 : Fin N) ≠ 3 := by fin_ne
lemma n7_z_m3 : (0 : Fin N) ≠ -3 := by fin_ne
lemma n7_p1_z : (1 : Fin N) ≠ 0 := by fin_ne
lemma n7_p1_m1 : (1 : Fin N) ≠ -1 := by fin_ne
lemma n7_p1_p2 : (1 : Fin N) ≠ 2 := by fin_ne
lemma n7_p1_m2 : (1 : Fin N) ≠ -2 := by fin_ne
lemma n7_p1_p3 : (1 : Fin N) ≠ 3 := by fin_ne
lemma n7_p1_m3 : (1 : Fin N) ≠ -3 := by fin_ne
lemma n7_m1_z : (-1 : Fin N) ≠ 0 := by fin_ne
lemma n7_m1_p1 : (-1 : Fin N) ≠ 1 := by fin_ne
lemma n7_m1_p2 : (-1 : Fin N) ≠ 2 := by fin_ne
lemma n7_m1_m2 : (-1 : Fin N) ≠ -2 := by fin_ne
lemma n7_m1_p3 : (-1 : Fin N) ≠ 3 := by fin_ne
lemma n7_m1_m3 : (-1 : Fin N) ≠ -3 := by fin_ne
lemma n7_p2_z : (2 : Fin N) ≠ 0 := by fin_ne
lemma n7_p2_p1 : (2 : Fin N) ≠ 1 := by fin_ne
lemma n7_p2_m1 : (2 : Fin N) ≠ -1 := by fin_ne
lemma n7_p2_m2 : (2 : Fin N) ≠ -2 := by fin_ne
lemma n7_p2_p3 : (2 : Fin N) ≠ 3 := by fin_ne
lemma n7_p2_m3 : (2 : Fin N) ≠ -3 := by fin_ne
lemma n7_m2_z : (-2 : Fin N) ≠ 0 := by fin_ne
lemma n7_m2_p1 : (-2 : Fin N) ≠ 1 := by fin_ne
lemma n7_m2_m1 : (-2 : Fin N) ≠ -1 := by fin_ne
lemma n7_m2_p2 : (-2 : Fin N) ≠ 2 := by fin_ne
lemma n7_m2_p3 : (-2 : Fin N) ≠ 3 := by fin_ne
lemma n7_m2_m3 : (-2 : Fin N) ≠ -3 := by fin_ne
lemma n7_p3_z : (3 : Fin N) ≠ 0 := by fin_ne
lemma n7_p3_p1 : (3 : Fin N) ≠ 1 := by fin_ne
lemma n7_p3_m1 : (3 : Fin N) ≠ -1 := by fin_ne
lemma n7_p3_p2 : (3 : Fin N) ≠ 2 := by fin_ne
lemma n7_p3_m2 : (3 : Fin N) ≠ -2 := by fin_ne
lemma n7_p3_m3 : (3 : Fin N) ≠ -3 := by fin_ne
lemma n7_m3_z : (-3 : Fin N) ≠ 0 := by fin_ne
lemma n7_m3_p1 : (-3 : Fin N) ≠ 1 := by fin_ne
lemma n7_m3_m1 : (-3 : Fin N) ≠ -1 := by fin_ne
lemma n7_m3_p2 : (-3 : Fin N) ≠ 2 := by fin_ne
lemma n7_m3_m2 : (-3 : Fin N) ≠ -2 := by fin_ne
lemma n7_m3_p3 : (-3 : Fin N) ≠ 3 := by fin_ne
end Facts7

/-- Offsets of the four bonds of a block. -/
def off5 : Fin 4 → Fin N := ![0, 1, 2, 3]

/-- Number of pairs of offsets `(a, b)` with `off5 b − off5 a = δ`. -/
noncomputable def W5 (δ : Fin N) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, if δ = off5 b - off5 a then 1 else 0

lemma W5_eq (δ : Fin N) : W5 δ = 4 * (if δ = 0 then 1 else 0) + 3 * (if δ = 1 then 1 else 0) +
    3 * (if δ = -1 then 1 else 0) + 2 * (if δ = 2 then 1 else 0) + 2 * (if δ = -2 then 1 else 0) +
    (if δ = 3 then 1 else 0) + (if δ = -3 then 1 else 0) := by
  have e1 : (2 : Fin N) - 1 = 1 := by ring
  have e2 : (3 : Fin N) - 1 = 2 := by ring
  have e3 : (3 : Fin N) - 2 = 1 := by ring
  have e4 : (1 : Fin N) - 2 = -1 := by ring
  have e5 : (1 : Fin N) - 3 = -2 := by ring
  have e6 : (2 : Fin N) - 3 = -1 := by ring
  have e7 : (0 : Fin N) - 1 = -1 := by ring
  have e8 : (0 : Fin N) - 2 = -2 := by ring
  have e9 : (0 : Fin N) - 3 = -3 := by ring
  simp only [W5, off5, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_self,
    sub_zero, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  ring

omit [NeZero N] in
lemma sum_exch4' (X : Fin 4 → Fin 4 → Fin N → Fin N → ℝ) :
    ∑ a, ∑ b, ∑ j, ∑ k, X a b j k = ∑ j, ∑ k, ∑ a, ∑ b, X a b j k := by
  calc _ = ∑ a, ∑ j, ∑ b, ∑ k, X a b j k := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ j, ∑ k, ∑ b, X a b j k :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ k, ∑ b, X a b j k := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-- **Uniform gap `1/5` of the periodic AKLT chain** for every `N ≥ 7`: `H² ≥ (1/5) H`. -/
theorem ring_gap5 (hN : 7 ≤ N) (ψ : St N) :
    (1 / 5 : ℝ) * inner ψ (Hring N ψ) ≤ inner (Hring N ψ) (Hring N ψ) := by
  have o1 := c1 hN
  have key := knabe (innerB N) (fun x => inner_self_nonneg x) (fun j : Fin N => rbond j)
    (fun j x y => bond_symm (k := j) (k' := j + 1)
      (fun h => o1 (by linear_combination -h)) x y)
    (fun j x => bond_idem (k := j) (k' := j + 1) (fun h => o1 (by linear_combination -h)) x)
    (fun j k => k - j = 1 ∨ k - j = -1)
    (by
      intro j k hjk ha x
      simp only [not_or] at ha
      have hne : k - j ≠ 0 := fun h => hjk (by linear_combination -h)
      exact bond_comm (fun h => hne (by rw [h]; ring))
        (fun h => ha.2 (by rw [h]; ring)) (fun h => ha.1 (by rw [← h]; ring))
        (fun h => hne (by linear_combination -h)) x)
    (fun i a => i + off5 a) (fun j k => W5 (k - j)) 4 3 (2 / 5)
    (by
      intro f
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
      simp only [block_sum f]
      rw [sum_exch4']
      simp only [W5, Finset.sum_mul])
    (by
      intro g
      rw [Finset.sum_comm]
      have h : ∀ a, ∑ i, g (i + off5 a) = ∑ j, g j := fun a =>
        Fintype.sum_equiv (Equiv.addRight (off5 a)) _ _ (fun i => rfl)
      simp only [h]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num)
    (by
      intro j; rw [sub_self, W5_eq]
      simp [n7_z_p1 hN, n7_z_m1 hN, n7_z_p2 hN, n7_z_m2 hN, n7_z_p3 hN, n7_z_m3 hN, n7_p1_z hN, n7_p1_m1 hN, n7_p1_p2 hN, n7_p1_m2 hN, n7_p1_p3 hN, n7_p1_m3 hN, n7_m1_z hN, n7_m1_p1 hN, n7_m1_p2 hN, n7_m1_m2 hN, n7_m1_p3 hN, n7_m1_m3 hN, n7_p2_z hN, n7_p2_p1 hN, n7_p2_m1 hN, n7_p2_m2 hN, n7_p2_p3 hN, n7_p2_m3 hN, n7_m2_z hN, n7_m2_p1 hN, n7_m2_m1 hN, n7_m2_p2 hN, n7_m2_p3 hN, n7_m2_m3 hN, n7_p3_z hN, n7_p3_p1 hN, n7_p3_m1 hN, n7_p3_p2 hN, n7_p3_m2 hN, n7_p3_m3 hN, n7_m3_z hN, n7_m3_p1 hN, n7_m3_m1 hN, n7_m3_p2 hN, n7_m3_m2 hN, n7_m3_p3 hN])
    (by
      intro j k _ ha
      rcases ha with h | h <;> rw [h, W5_eq]
      · simp [n7_z_p1 hN, n7_z_m1 hN, n7_z_p2 hN, n7_z_m2 hN, n7_z_p3 hN, n7_z_m3 hN, n7_p1_z hN, n7_p1_m1 hN, n7_p1_p2 hN, n7_p1_m2 hN, n7_p1_p3 hN, n7_p1_m3 hN, n7_m1_z hN, n7_m1_p1 hN, n7_m1_p2 hN, n7_m1_m2 hN, n7_m1_p3 hN, n7_m1_m3 hN, n7_p2_z hN, n7_p2_p1 hN, n7_p2_m1 hN, n7_p2_m2 hN, n7_p2_p3 hN, n7_p2_m3 hN, n7_m2_z hN, n7_m2_p1 hN, n7_m2_m1 hN, n7_m2_p2 hN, n7_m2_p3 hN, n7_m2_m3 hN, n7_p3_z hN, n7_p3_p1 hN, n7_p3_m1 hN, n7_p3_p2 hN, n7_p3_m2 hN, n7_p3_m3 hN, n7_m3_z hN, n7_m3_p1 hN, n7_m3_m1 hN, n7_m3_p2 hN, n7_m3_m2 hN, n7_m3_p3 hN]
      · simp [n7_z_p1 hN, n7_z_m1 hN, n7_z_p2 hN, n7_z_m2 hN, n7_z_p3 hN, n7_z_m3 hN, n7_p1_z hN, n7_p1_m1 hN, n7_p1_p2 hN, n7_p1_m2 hN, n7_p1_p3 hN, n7_p1_m3 hN, n7_m1_z hN, n7_m1_p1 hN, n7_m1_p2 hN, n7_m1_m2 hN, n7_m1_p3 hN, n7_m1_m3 hN, n7_p2_z hN, n7_p2_p1 hN, n7_p2_m1 hN, n7_p2_m2 hN, n7_p2_p3 hN, n7_p2_m3 hN, n7_m2_z hN, n7_m2_p1 hN, n7_m2_m1 hN, n7_m2_p2 hN, n7_m2_p3 hN, n7_m2_m3 hN, n7_p3_z hN, n7_p3_p1 hN, n7_p3_m1 hN, n7_p3_p2 hN, n7_p3_m2 hN, n7_p3_m3 hN, n7_m3_z hN, n7_m3_p1 hN, n7_m3_m1 hN, n7_m3_p2 hN, n7_m3_m2 hN, n7_m3_p3 hN])
    (by
      intro j k hjk
      have hne : k - j ≠ 0 := fun h => hjk (by linear_combination -h)
      rw [W5_eq]
      by_cases h1 : k - j = 1
      · simp [h1, n7_z_p1 hN, n7_z_m1 hN, n7_z_p2 hN, n7_z_m2 hN, n7_z_p3 hN, n7_z_m3 hN, n7_p1_z hN, n7_p1_m1 hN, n7_p1_p2 hN, n7_p1_m2 hN, n7_p1_p3 hN, n7_p1_m3 hN, n7_m1_z hN, n7_m1_p1 hN, n7_m1_p2 hN, n7_m1_m2 hN, n7_m1_p3 hN, n7_m1_m3 hN, n7_p2_z hN, n7_p2_p1 hN, n7_p2_m1 hN, n7_p2_m2 hN, n7_p2_p3 hN, n7_p2_m3 hN, n7_m2_z hN, n7_m2_p1 hN, n7_m2_m1 hN, n7_m2_p2 hN, n7_m2_p3 hN, n7_m2_m3 hN, n7_p3_z hN, n7_p3_p1 hN, n7_p3_m1 hN, n7_p3_p2 hN, n7_p3_m2 hN, n7_p3_m3 hN, n7_m3_z hN, n7_m3_p1 hN, n7_m3_m1 hN, n7_m3_p2 hN, n7_m3_m2 hN, n7_m3_p3 hN]
      by_cases h2 : k - j = -1
      · simp [h2, n7_z_p1 hN, n7_z_m1 hN, n7_z_p2 hN, n7_z_m2 hN, n7_z_p3 hN, n7_z_m3 hN, n7_p1_z hN, n7_p1_m1 hN, n7_p1_p2 hN, n7_p1_m2 hN, n7_p1_p3 hN, n7_p1_m3 hN, n7_m1_z hN, n7_m1_p1 hN, n7_m1_p2 hN, n7_m1_m2 hN, n7_m1_p3 hN, n7_m1_m3 hN, n7_p2_z hN, n7_p2_p1 hN, n7_p2_m1 hN, n7_p2_m2 hN, n7_p2_p3 hN, n7_p2_m3 hN, n7_m2_z hN, n7_m2_p1 hN, n7_m2_m1 hN, n7_m2_p2 hN, n7_m2_p3 hN, n7_m2_m3 hN, n7_p3_z hN, n7_p3_p1 hN, n7_p3_m1 hN, n7_p3_p2 hN, n7_p3_m2 hN, n7_p3_m3 hN, n7_m3_z hN, n7_m3_p1 hN, n7_m3_m1 hN, n7_m3_p2 hN, n7_m3_m2 hN, n7_m3_p3 hN]
      by_cases h3 : k - j = 2
      · simp [h3, n7_z_p1 hN, n7_z_m1 hN, n7_z_p2 hN, n7_z_m2 hN, n7_z_p3 hN, n7_z_m3 hN, n7_p1_z hN, n7_p1_m1 hN, n7_p1_p2 hN, n7_p1_m2 hN, n7_p1_p3 hN, n7_p1_m3 hN, n7_m1_z hN, n7_m1_p1 hN, n7_m1_p2 hN, n7_m1_m2 hN, n7_m1_p3 hN, n7_m1_m3 hN, n7_p2_z hN, n7_p2_p1 hN, n7_p2_m1 hN, n7_p2_m2 hN, n7_p2_p3 hN, n7_p2_m3 hN, n7_m2_z hN, n7_m2_p1 hN, n7_m2_m1 hN, n7_m2_p2 hN, n7_m2_p3 hN, n7_m2_m3 hN, n7_p3_z hN, n7_p3_p1 hN, n7_p3_m1 hN, n7_p3_p2 hN, n7_p3_m2 hN, n7_p3_m3 hN, n7_m3_z hN, n7_m3_p1 hN, n7_m3_m1 hN, n7_m3_p2 hN, n7_m3_m2 hN, n7_m3_p3 hN]; norm_num
      by_cases h4 : k - j = -2
      · simp [h4, n7_z_p1 hN, n7_z_m1 hN, n7_z_p2 hN, n7_z_m2 hN, n7_z_p3 hN, n7_z_m3 hN, n7_p1_z hN, n7_p1_m1 hN, n7_p1_p2 hN, n7_p1_m2 hN, n7_p1_p3 hN, n7_p1_m3 hN, n7_m1_z hN, n7_m1_p1 hN, n7_m1_p2 hN, n7_m1_m2 hN, n7_m1_p3 hN, n7_m1_m3 hN, n7_p2_z hN, n7_p2_p1 hN, n7_p2_m1 hN, n7_p2_m2 hN, n7_p2_p3 hN, n7_p2_m3 hN, n7_m2_z hN, n7_m2_p1 hN, n7_m2_m1 hN, n7_m2_p2 hN, n7_m2_p3 hN, n7_m2_m3 hN, n7_p3_z hN, n7_p3_p1 hN, n7_p3_m1 hN, n7_p3_p2 hN, n7_p3_m2 hN, n7_p3_m3 hN, n7_m3_z hN, n7_m3_p1 hN, n7_m3_m1 hN, n7_m3_p2 hN, n7_m3_m2 hN, n7_m3_p3 hN]; norm_num
      by_cases h5 : k - j = 3
      · simp [h5, n7_z_p1 hN, n7_z_m1 hN, n7_z_p2 hN, n7_z_m2 hN, n7_z_p3 hN, n7_z_m3 hN, n7_p1_z hN, n7_p1_m1 hN, n7_p1_p2 hN, n7_p1_m2 hN, n7_p1_p3 hN, n7_p1_m3 hN, n7_m1_z hN, n7_m1_p1 hN, n7_m1_p2 hN, n7_m1_m2 hN, n7_m1_p3 hN, n7_m1_m3 hN, n7_p2_z hN, n7_p2_p1 hN, n7_p2_m1 hN, n7_p2_m2 hN, n7_p2_p3 hN, n7_p2_m3 hN, n7_m2_z hN, n7_m2_p1 hN, n7_m2_m1 hN, n7_m2_p2 hN, n7_m2_p3 hN, n7_m2_m3 hN, n7_p3_z hN, n7_p3_p1 hN, n7_p3_m1 hN, n7_p3_p2 hN, n7_p3_m2 hN, n7_p3_m3 hN, n7_m3_z hN, n7_m3_p1 hN, n7_m3_m1 hN, n7_m3_p2 hN, n7_m3_m2 hN, n7_m3_p3 hN]
      by_cases h6 : k - j = -3
      · simp [h6, n7_z_p1 hN, n7_z_m1 hN, n7_z_p2 hN, n7_z_m2 hN, n7_z_p3 hN, n7_z_m3 hN, n7_p1_z hN, n7_p1_m1 hN, n7_p1_p2 hN, n7_p1_m2 hN, n7_p1_p3 hN, n7_p1_m3 hN, n7_m1_z hN, n7_m1_p1 hN, n7_m1_p2 hN, n7_m1_m2 hN, n7_m1_p3 hN, n7_m1_m3 hN, n7_p2_z hN, n7_p2_p1 hN, n7_p2_m1 hN, n7_p2_m2 hN, n7_p2_p3 hN, n7_p2_m3 hN, n7_m2_z hN, n7_m2_p1 hN, n7_m2_m1 hN, n7_m2_p2 hN, n7_m2_p3 hN, n7_m2_m3 hN, n7_p3_z hN, n7_p3_p1 hN, n7_p3_m1 hN, n7_p3_p2 hN, n7_p3_m2 hN, n7_p3_m3 hN, n7_m3_z hN, n7_m3_p1 hN, n7_m3_m1 hN, n7_m3_p2 hN, n7_m3_m2 hN, n7_m3_p3 hN]
      simp [hne, h1, h2, h3, h4, h5, h6])
    (by
      intro i x
      have e : ∑ a : Fin 4, rbond (i + off5 a) x =
          bond i (i + 1) x + bond (i + 1) (i + 2) x + bond (i + 2) (i + 3) x +
            bond (i + 3) (i + 4) x := by
        have e1 : i + 1 + 1 = i + 2 := by ring
        have e2 : i + 2 + 1 = i + 3 := by ring
        have e3 : i + 3 + 1 = i + 4 := by ring
        simp only [Fin.sum_univ_four, off5, rbond_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, add_zero, e1, e2, e3]
      rw [innerB_apply, innerB_apply, e]
      have hd : Distinct5 i (i + 1) (i + 2) (i + 3) (i + 4) :=
        ⟨fun h => c1 hN (by linear_combination -h), fun h => c2 hN (by linear_combination -h),
          fun h => c3 hN (by linear_combination -h), fun h => c4 hN (by linear_combination -h),
          fun h => c1 hN (by linear_combination -h), fun h => c2 hN (by linear_combination -h),
          fun h => c3 hN (by linear_combination -h), fun h => c1 hN (by linear_combination -h),
          fun h => c2 hN (by linear_combination -h), fun h => c1 hN (by linear_combination -h)⟩
      exact local_gap5 hd x)
    ψ
  have e : (∑ j : Fin N, rbond j ψ) = Hring N ψ := by simp [Hring, LinearMap.sum_apply]
  rw [e, innerB_apply, innerB_apply] at key
  linarith

/-- Every eigenvalue `E` of the periodic AKLT Hamiltonian on `N ≥ 7` sites is `0` or `≥ 1/5`. -/
theorem ring_spectrum5 (hN : 7 ≤ N) (ψ : St N) (hψ : ψ ≠ 0) (E : ℝ) (hE : Hring N ψ = E • ψ) :
    E = 0 ∨ 1 / 5 ≤ E := by
  have hg := ring_gap5 hN ψ
  have hn := ring_energy_nonneg (by omega) ψ
  have hpos : 0 < inner ψ ψ := by
    rcases (inner_self_nonneg ψ).lt_or_eq with h | h
    · exact h
    · exfalso; apply hψ; funext σ
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => mul_self_nonneg (ψ σ))).1 h.symm σ
        (Finset.mem_univ _)
      simpa using this
  have e1 : inner ψ (E • ψ) = E * inner ψ ψ := by
    simp only [inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : inner (E • ψ) (E • ψ) = E * E * inner ψ ψ := by
    simp only [inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hE, e1, e2] at hg; rw [hE, e1] at hn
  have hE0 : 0 ≤ E := nonneg_of_mul_nonneg_left (by linarith) hpos
  have h' : E * (1 / 5) ≤ E * E := by nlinarith
  rcases hE0.lt_or_eq with h | h
  · right; exact le_of_mul_le_mul_left h' h
  · left; exact h.symm

end APEX.AKLT.Gap

