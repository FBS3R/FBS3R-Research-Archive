import APEX.AKLT.GapLocal

namespace APEX.AKLT.Gap
open APEX.AKLT.Chain APEX.AKLT.GroundSpace BigOperators

/-- `6 h₅` acting on a 5-site wave function `y`. -/
noncomputable def G5 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (a b c d e : Fin 3) : ℝ :=
  ∑ p, ∑ q, ((tab a b p q : ℝ) * y p q c d e + (tab b c p q : ℝ) * y a p q d e +
    (tab c d p q : ℝ) * y a b p q e + (tab d e p q : ℝ) * y a b c p q)

lemma G5_00000 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 0 0 0 = 24 * y 0 0 0 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00001 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 0 0 1 = 21 * y 0 0 0 0 1 + 3 * y 0 0 0 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00002 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 0 0 2 = 19 * y 0 0 0 0 2 + 2 * y 0 0 0 1 1 + y 0 0 0 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00010 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 0 1 0 = 3 * y 0 0 0 0 1 + 18 * y 0 0 0 1 0 + 3 * y 0 0 1 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00011 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 0 1 1 = 2 * y 0 0 0 0 2 + 19 * y 0 0 0 1 1 + 2 * y 0 0 0 2 0 + 3 * y 0 0 1 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00012 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 0 1 2 = 18 * y 0 0 0 1 2 + 3 * y 0 0 0 2 1 + 3 * y 0 0 1 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00020 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 0 2 0 = y 0 0 0 0 2 + 2 * y 0 0 0 1 1 + 14 * y 0 0 0 2 0 + 2 * y 0 0 1 1 0 + y 0 0 2 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00021 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 0 2 1 = 3 * y 0 0 0 1 2 + 16 * y 0 0 0 2 1 + 2 * y 0 0 1 1 1 + y 0 0 2 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00022 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 0 2 2 = 19 * y 0 0 0 2 2 + 2 * y 0 0 1 1 2 + y 0 0 2 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00100 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 1 0 0 = 3 * y 0 0 0 1 0 + 18 * y 0 0 1 0 0 + 3 * y 0 1 0 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00101 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 1 0 1 = 3 * y 0 0 0 1 1 + 15 * y 0 0 1 0 1 + 3 * y 0 0 1 1 0 + 3 * y 0 1 0 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00102 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 1 0 2 = 3 * y 0 0 0 1 2 + 13 * y 0 0 1 0 2 + 2 * y 0 0 1 1 1 + y 0 0 1 2 0 + 3 * y 0 1 0 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00110 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 1 1 0 = 2 * y 0 0 0 2 0 + 3 * y 0 0 1 0 1 + 16 * y 0 0 1 1 0 + 2 * y 0 0 2 0 0 + 3 * y 0 1 0 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00111 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 1 1 1 = 2 * y 0 0 0 2 1 + 2 * y 0 0 1 0 2 + 17 * y 0 0 1 1 1 + 2 * y 0 0 1 2 0 + 2 * y 0 0 2 0 1 + 3 * y 0 1 0 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00112 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 1 1 2 = 2 * y 0 0 0 2 2 + 16 * y 0 0 1 1 2 + 3 * y 0 0 1 2 1 + 2 * y 0 0 2 0 2 + 3 * y 0 1 0 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00120 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 1 2 0 = y 0 0 1 0 2 + 2 * y 0 0 1 1 1 + 13 * y 0 0 1 2 0 + 3 * y 0 0 2 1 0 + 3 * y 0 1 0 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00121 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 1 2 1 = 3 * y 0 0 1 1 2 + 15 * y 0 0 1 2 1 + 3 * y 0 0 2 1 1 + 3 * y 0 1 0 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00122 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 1 2 2 = 18 * y 0 0 1 2 2 + 3 * y 0 0 2 1 2 + 3 * y 0 1 0 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00200 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 2 0 0 = y 0 0 0 2 0 + 2 * y 0 0 1 1 0 + 14 * y 0 0 2 0 0 + 2 * y 0 1 1 0 0 + y 0 2 0 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00201 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 2 0 1 = y 0 0 0 2 1 + 2 * y 0 0 1 1 1 + 11 * y 0 0 2 0 1 + 3 * y 0 0 2 1 0 + 2 * y 0 1 1 0 1 + y 0 2 0 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00202 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 2 0 2 = y 0 0 0 2 2 + 2 * y 0 0 1 1 2 + 9 * y 0 0 2 0 2 + 2 * y 0 0 2 1 1 + y 0 0 2 2 0 + 2 * y 0 1 1 0 2 + y 0 2 0 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00210 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 2 1 0 = 3 * y 0 0 1 2 0 + 3 * y 0 0 2 0 1 + 13 * y 0 0 2 1 0 + 2 * y 0 1 1 1 0 + y 0 2 0 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00211 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 2 1 1 = 3 * y 0 0 1 2 1 + 2 * y 0 0 2 0 2 + 14 * y 0 0 2 1 1 + 2 * y 0 0 2 2 0 + 2 * y 0 1 1 1 1 + y 0 2 0 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00212 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 2 1 2 = 3 * y 0 0 1 2 2 + 13 * y 0 0 2 1 2 + 3 * y 0 0 2 2 1 + 2 * y 0 1 1 1 2 + y 0 2 0 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00220 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 2 2 0 = y 0 0 2 0 2 + 2 * y 0 0 2 1 1 + 14 * y 0 0 2 2 0 + 2 * y 0 1 1 2 0 + y 0 2 0 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00221 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 2 2 1 = 3 * y 0 0 2 1 2 + 16 * y 0 0 2 2 1 + 2 * y 0 1 1 2 1 + y 0 2 0 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_00222 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 0 2 2 2 = 19 * y 0 0 2 2 2 + 2 * y 0 1 1 2 2 + y 0 2 0 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01000 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 0 0 0 = 3 * y 0 0 1 0 0 + 18 * y 0 1 0 0 0 + 3 * y 1 0 0 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01001 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 0 0 1 = 3 * y 0 0 1 0 1 + 15 * y 0 1 0 0 1 + 3 * y 0 1 0 1 0 + 3 * y 1 0 0 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01002 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 0 0 2 = 3 * y 0 0 1 0 2 + 13 * y 0 1 0 0 2 + 2 * y 0 1 0 1 1 + y 0 1 0 2 0 + 3 * y 1 0 0 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01010 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 0 1 0 = 3 * y 0 0 1 1 0 + 3 * y 0 1 0 0 1 + 12 * y 0 1 0 1 0 + 3 * y 0 1 1 0 0 + 3 * y 1 0 0 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01011 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 0 1 1 = 3 * y 0 0 1 1 1 + 2 * y 0 1 0 0 2 + 13 * y 0 1 0 1 1 + 2 * y 0 1 0 2 0 + 3 * y 0 1 1 0 1 + 3 * y 1 0 0 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01012 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 0 1 2 = 3 * y 0 0 1 1 2 + 12 * y 0 1 0 1 2 + 3 * y 0 1 0 2 1 + 3 * y 0 1 1 0 2 + 3 * y 1 0 0 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01020 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 0 2 0 = 3 * y 0 0 1 2 0 + y 0 1 0 0 2 + 2 * y 0 1 0 1 1 + 8 * y 0 1 0 2 0 + 2 * y 0 1 1 1 0 + y 0 1 2 0 0 + 3 * y 1 0 0 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01021 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 0 2 1 = 3 * y 0 0 1 2 1 + 3 * y 0 1 0 1 2 + 10 * y 0 1 0 2 1 + 2 * y 0 1 1 1 1 + y 0 1 2 0 1 + 3 * y 1 0 0 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01022 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 0 2 2 = 3 * y 0 0 1 2 2 + 13 * y 0 1 0 2 2 + 2 * y 0 1 1 1 2 + y 0 1 2 0 2 + 3 * y 1 0 0 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01100 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 1 0 0 = 2 * y 0 0 2 0 0 + 3 * y 0 1 0 1 0 + 16 * y 0 1 1 0 0 + 2 * y 0 2 0 0 0 + 3 * y 1 0 1 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01101 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 1 0 1 = 2 * y 0 0 2 0 1 + 3 * y 0 1 0 1 1 + 13 * y 0 1 1 0 1 + 3 * y 0 1 1 1 0 + 2 * y 0 2 0 0 1 + 3 * y 1 0 1 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01102 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 1 0 2 = 2 * y 0 0 2 0 2 + 3 * y 0 1 0 1 2 + 11 * y 0 1 1 0 2 + 2 * y 0 1 1 1 1 + y 0 1 1 2 0 + 2 * y 0 2 0 0 2 + 3 * y 1 0 1 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01110 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 1 1 0 = 2 * y 0 0 2 1 0 + 2 * y 0 1 0 2 0 + 3 * y 0 1 1 0 1 + 14 * y 0 1 1 1 0 + 2 * y 0 1 2 0 0 + 2 * y 0 2 0 1 0 + 3 * y 1 0 1 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01111 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 1 1 1 = 2 * y 0 0 2 1 1 + 2 * y 0 1 0 2 1 + 2 * y 0 1 1 0 2 + 15 * y 0 1 1 1 1 + 2 * y 0 1 1 2 0 + 2 * y 0 1 2 0 1 + 2 * y 0 2 0 1 1 + 3 * y 1 0 1 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01112 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 1 1 2 = 2 * y 0 0 2 1 2 + 2 * y 0 1 0 2 2 + 14 * y 0 1 1 1 2 + 3 * y 0 1 1 2 1 + 2 * y 0 1 2 0 2 + 2 * y 0 2 0 1 2 + 3 * y 1 0 1 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01120 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 1 2 0 = 2 * y 0 0 2 2 0 + y 0 1 1 0 2 + 2 * y 0 1 1 1 1 + 11 * y 0 1 1 2 0 + 3 * y 0 1 2 1 0 + 2 * y 0 2 0 2 0 + 3 * y 1 0 1 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01121 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 1 2 1 = 2 * y 0 0 2 2 1 + 3 * y 0 1 1 1 2 + 13 * y 0 1 1 2 1 + 3 * y 0 1 2 1 1 + 2 * y 0 2 0 2 1 + 3 * y 1 0 1 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01122 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 1 2 2 = 2 * y 0 0 2 2 2 + 16 * y 0 1 1 2 2 + 3 * y 0 1 2 1 2 + 2 * y 0 2 0 2 2 + 3 * y 1 0 1 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01200 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 2 0 0 = y 0 1 0 2 0 + 2 * y 0 1 1 1 0 + 13 * y 0 1 2 0 0 + 3 * y 0 2 1 0 0 + 3 * y 1 0 2 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01201 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 2 0 1 = y 0 1 0 2 1 + 2 * y 0 1 1 1 1 + 10 * y 0 1 2 0 1 + 3 * y 0 1 2 1 0 + 3 * y 0 2 1 0 1 + 3 * y 1 0 2 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01202 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 2 0 2 = y 0 1 0 2 2 + 2 * y 0 1 1 1 2 + 8 * y 0 1 2 0 2 + 2 * y 0 1 2 1 1 + y 0 1 2 2 0 + 3 * y 0 2 1 0 2 + 3 * y 1 0 2 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01210 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 2 1 0 = 3 * y 0 1 1 2 0 + 3 * y 0 1 2 0 1 + 12 * y 0 1 2 1 0 + 3 * y 0 2 1 1 0 + 3 * y 1 0 2 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01211 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 2 1 1 = 3 * y 0 1 1 2 1 + 2 * y 0 1 2 0 2 + 13 * y 0 1 2 1 1 + 2 * y 0 1 2 2 0 + 3 * y 0 2 1 1 1 + 3 * y 1 0 2 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01212 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 2 1 2 = 3 * y 0 1 1 2 2 + 12 * y 0 1 2 1 2 + 3 * y 0 1 2 2 1 + 3 * y 0 2 1 1 2 + 3 * y 1 0 2 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01220 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 2 2 0 = y 0 1 2 0 2 + 2 * y 0 1 2 1 1 + 13 * y 0 1 2 2 0 + 3 * y 0 2 1 2 0 + 3 * y 1 0 2 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01221 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 2 2 1 = 3 * y 0 1 2 1 2 + 15 * y 0 1 2 2 1 + 3 * y 0 2 1 2 1 + 3 * y 1 0 2 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_01222 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 1 2 2 2 = 18 * y 0 1 2 2 2 + 3 * y 0 2 1 2 2 + 3 * y 1 0 2 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02000 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 0 0 0 = y 0 0 2 0 0 + 2 * y 0 1 1 0 0 + 14 * y 0 2 0 0 0 + 2 * y 1 1 0 0 0 + y 2 0 0 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02001 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 0 0 1 = y 0 0 2 0 1 + 2 * y 0 1 1 0 1 + 11 * y 0 2 0 0 1 + 3 * y 0 2 0 1 0 + 2 * y 1 1 0 0 1 + y 2 0 0 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02002 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 0 0 2 = y 0 0 2 0 2 + 2 * y 0 1 1 0 2 + 9 * y 0 2 0 0 2 + 2 * y 0 2 0 1 1 + y 0 2 0 2 0 + 2 * y 1 1 0 0 2 + y 2 0 0 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02010 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 0 1 0 = y 0 0 2 1 0 + 2 * y 0 1 1 1 0 + 3 * y 0 2 0 0 1 + 8 * y 0 2 0 1 0 + 3 * y 0 2 1 0 0 + 2 * y 1 1 0 1 0 + y 2 0 0 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02011 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 0 1 1 = y 0 0 2 1 1 + 2 * y 0 1 1 1 1 + 2 * y 0 2 0 0 2 + 9 * y 0 2 0 1 1 + 2 * y 0 2 0 2 0 + 3 * y 0 2 1 0 1 + 2 * y 1 1 0 1 1 + y 2 0 0 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02012 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 0 1 2 = y 0 0 2 1 2 + 2 * y 0 1 1 1 2 + 8 * y 0 2 0 1 2 + 3 * y 0 2 0 2 1 + 3 * y 0 2 1 0 2 + 2 * y 1 1 0 1 2 + y 2 0 0 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02020 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 0 2 0 = y 0 0 2 2 0 + 2 * y 0 1 1 2 0 + y 0 2 0 0 2 + 2 * y 0 2 0 1 1 + 4 * y 0 2 0 2 0 + 2 * y 0 2 1 1 0 + y 0 2 2 0 0 + 2 * y 1 1 0 2 0 + y 2 0 0 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02021 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 0 2 1 = y 0 0 2 2 1 + 2 * y 0 1 1 2 1 + 3 * y 0 2 0 1 2 + 6 * y 0 2 0 2 1 + 2 * y 0 2 1 1 1 + y 0 2 2 0 1 + 2 * y 1 1 0 2 1 + y 2 0 0 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02022 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 0 2 2 = y 0 0 2 2 2 + 2 * y 0 1 1 2 2 + 9 * y 0 2 0 2 2 + 2 * y 0 2 1 1 2 + y 0 2 2 0 2 + 2 * y 1 1 0 2 2 + y 2 0 0 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02100 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 1 0 0 = 3 * y 0 1 2 0 0 + 3 * y 0 2 0 1 0 + 13 * y 0 2 1 0 0 + 2 * y 1 1 1 0 0 + y 2 0 1 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02101 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 1 0 1 = 3 * y 0 1 2 0 1 + 3 * y 0 2 0 1 1 + 10 * y 0 2 1 0 1 + 3 * y 0 2 1 1 0 + 2 * y 1 1 1 0 1 + y 2 0 1 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02102 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 1 0 2 = 3 * y 0 1 2 0 2 + 3 * y 0 2 0 1 2 + 8 * y 0 2 1 0 2 + 2 * y 0 2 1 1 1 + y 0 2 1 2 0 + 2 * y 1 1 1 0 2 + y 2 0 1 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02110 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 1 1 0 = 3 * y 0 1 2 1 0 + 2 * y 0 2 0 2 0 + 3 * y 0 2 1 0 1 + 11 * y 0 2 1 1 0 + 2 * y 0 2 2 0 0 + 2 * y 1 1 1 1 0 + y 2 0 1 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02111 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 1 1 1 = 3 * y 0 1 2 1 1 + 2 * y 0 2 0 2 1 + 2 * y 0 2 1 0 2 + 12 * y 0 2 1 1 1 + 2 * y 0 2 1 2 0 + 2 * y 0 2 2 0 1 + 2 * y 1 1 1 1 1 + y 2 0 1 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02112 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 1 1 2 = 3 * y 0 1 2 1 2 + 2 * y 0 2 0 2 2 + 11 * y 0 2 1 1 2 + 3 * y 0 2 1 2 1 + 2 * y 0 2 2 0 2 + 2 * y 1 1 1 1 2 + y 2 0 1 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02120 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 1 2 0 = 3 * y 0 1 2 2 0 + y 0 2 1 0 2 + 2 * y 0 2 1 1 1 + 8 * y 0 2 1 2 0 + 3 * y 0 2 2 1 0 + 2 * y 1 1 1 2 0 + y 2 0 1 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02121 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 1 2 1 = 3 * y 0 1 2 2 1 + 3 * y 0 2 1 1 2 + 10 * y 0 2 1 2 1 + 3 * y 0 2 2 1 1 + 2 * y 1 1 1 2 1 + y 2 0 1 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02122 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 1 2 2 = 3 * y 0 1 2 2 2 + 13 * y 0 2 1 2 2 + 3 * y 0 2 2 1 2 + 2 * y 1 1 1 2 2 + y 2 0 1 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02200 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 2 0 0 = y 0 2 0 2 0 + 2 * y 0 2 1 1 0 + 14 * y 0 2 2 0 0 + 2 * y 1 1 2 0 0 + y 2 0 2 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02201 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 2 0 1 = y 0 2 0 2 1 + 2 * y 0 2 1 1 1 + 11 * y 0 2 2 0 1 + 3 * y 0 2 2 1 0 + 2 * y 1 1 2 0 1 + y 2 0 2 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02202 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 2 0 2 = y 0 2 0 2 2 + 2 * y 0 2 1 1 2 + 9 * y 0 2 2 0 2 + 2 * y 0 2 2 1 1 + y 0 2 2 2 0 + 2 * y 1 1 2 0 2 + y 2 0 2 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02210 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 2 1 0 = 3 * y 0 2 1 2 0 + 3 * y 0 2 2 0 1 + 13 * y 0 2 2 1 0 + 2 * y 1 1 2 1 0 + y 2 0 2 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02211 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 2 1 1 = 3 * y 0 2 1 2 1 + 2 * y 0 2 2 0 2 + 14 * y 0 2 2 1 1 + 2 * y 0 2 2 2 0 + 2 * y 1 1 2 1 1 + y 2 0 2 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02212 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 2 1 2 = 3 * y 0 2 1 2 2 + 13 * y 0 2 2 1 2 + 3 * y 0 2 2 2 1 + 2 * y 1 1 2 1 2 + y 2 0 2 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02220 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 2 2 0 = y 0 2 2 0 2 + 2 * y 0 2 2 1 1 + 14 * y 0 2 2 2 0 + 2 * y 1 1 2 2 0 + y 2 0 2 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02221 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 2 2 1 = 3 * y 0 2 2 1 2 + 16 * y 0 2 2 2 1 + 2 * y 1 1 2 2 1 + y 2 0 2 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_02222 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 0 2 2 2 2 = 19 * y 0 2 2 2 2 + 2 * y 1 1 2 2 2 + y 2 0 2 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10000 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 0 0 0 = 3 * y 0 1 0 0 0 + 21 * y 1 0 0 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10001 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 0 0 1 = 3 * y 0 1 0 0 1 + 18 * y 1 0 0 0 1 + 3 * y 1 0 0 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10002 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 0 0 2 = 3 * y 0 1 0 0 2 + 16 * y 1 0 0 0 2 + 2 * y 1 0 0 1 1 + y 1 0 0 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10010 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 0 1 0 = 3 * y 0 1 0 1 0 + 3 * y 1 0 0 0 1 + 15 * y 1 0 0 1 0 + 3 * y 1 0 1 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10011 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 0 1 1 = 3 * y 0 1 0 1 1 + 2 * y 1 0 0 0 2 + 16 * y 1 0 0 1 1 + 2 * y 1 0 0 2 0 + 3 * y 1 0 1 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10012 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 0 1 2 = 3 * y 0 1 0 1 2 + 15 * y 1 0 0 1 2 + 3 * y 1 0 0 2 1 + 3 * y 1 0 1 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10020 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 0 2 0 = 3 * y 0 1 0 2 0 + y 1 0 0 0 2 + 2 * y 1 0 0 1 1 + 11 * y 1 0 0 2 0 + 2 * y 1 0 1 1 0 + y 1 0 2 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10021 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 0 2 1 = 3 * y 0 1 0 2 1 + 3 * y 1 0 0 1 2 + 13 * y 1 0 0 2 1 + 2 * y 1 0 1 1 1 + y 1 0 2 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10022 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 0 2 2 = 3 * y 0 1 0 2 2 + 16 * y 1 0 0 2 2 + 2 * y 1 0 1 1 2 + y 1 0 2 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10100 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 1 0 0 = 3 * y 0 1 1 0 0 + 3 * y 1 0 0 1 0 + 15 * y 1 0 1 0 0 + 3 * y 1 1 0 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10101 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 1 0 1 = 3 * y 0 1 1 0 1 + 3 * y 1 0 0 1 1 + 12 * y 1 0 1 0 1 + 3 * y 1 0 1 1 0 + 3 * y 1 1 0 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10102 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 1 0 2 = 3 * y 0 1 1 0 2 + 3 * y 1 0 0 1 2 + 10 * y 1 0 1 0 2 + 2 * y 1 0 1 1 1 + y 1 0 1 2 0 + 3 * y 1 1 0 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10110 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 1 1 0 = 3 * y 0 1 1 1 0 + 2 * y 1 0 0 2 0 + 3 * y 1 0 1 0 1 + 13 * y 1 0 1 1 0 + 2 * y 1 0 2 0 0 + 3 * y 1 1 0 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10111 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 1 1 1 = 3 * y 0 1 1 1 1 + 2 * y 1 0 0 2 1 + 2 * y 1 0 1 0 2 + 14 * y 1 0 1 1 1 + 2 * y 1 0 1 2 0 + 2 * y 1 0 2 0 1 + 3 * y 1 1 0 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10112 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 1 1 2 = 3 * y 0 1 1 1 2 + 2 * y 1 0 0 2 2 + 13 * y 1 0 1 1 2 + 3 * y 1 0 1 2 1 + 2 * y 1 0 2 0 2 + 3 * y 1 1 0 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10120 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 1 2 0 = 3 * y 0 1 1 2 0 + y 1 0 1 0 2 + 2 * y 1 0 1 1 1 + 10 * y 1 0 1 2 0 + 3 * y 1 0 2 1 0 + 3 * y 1 1 0 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10121 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 1 2 1 = 3 * y 0 1 1 2 1 + 3 * y 1 0 1 1 2 + 12 * y 1 0 1 2 1 + 3 * y 1 0 2 1 1 + 3 * y 1 1 0 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10122 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 1 2 2 = 3 * y 0 1 1 2 2 + 15 * y 1 0 1 2 2 + 3 * y 1 0 2 1 2 + 3 * y 1 1 0 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10200 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 2 0 0 = 3 * y 0 1 2 0 0 + y 1 0 0 2 0 + 2 * y 1 0 1 1 0 + 11 * y 1 0 2 0 0 + 2 * y 1 1 1 0 0 + y 1 2 0 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10201 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 2 0 1 = 3 * y 0 1 2 0 1 + y 1 0 0 2 1 + 2 * y 1 0 1 1 1 + 8 * y 1 0 2 0 1 + 3 * y 1 0 2 1 0 + 2 * y 1 1 1 0 1 + y 1 2 0 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10202 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 2 0 2 = 3 * y 0 1 2 0 2 + y 1 0 0 2 2 + 2 * y 1 0 1 1 2 + 6 * y 1 0 2 0 2 + 2 * y 1 0 2 1 1 + y 1 0 2 2 0 + 2 * y 1 1 1 0 2 + y 1 2 0 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10210 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 2 1 0 = 3 * y 0 1 2 1 0 + 3 * y 1 0 1 2 0 + 3 * y 1 0 2 0 1 + 10 * y 1 0 2 1 0 + 2 * y 1 1 1 1 0 + y 1 2 0 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10211 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 2 1 1 = 3 * y 0 1 2 1 1 + 3 * y 1 0 1 2 1 + 2 * y 1 0 2 0 2 + 11 * y 1 0 2 1 1 + 2 * y 1 0 2 2 0 + 2 * y 1 1 1 1 1 + y 1 2 0 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10212 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 2 1 2 = 3 * y 0 1 2 1 2 + 3 * y 1 0 1 2 2 + 10 * y 1 0 2 1 2 + 3 * y 1 0 2 2 1 + 2 * y 1 1 1 1 2 + y 1 2 0 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10220 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 2 2 0 = 3 * y 0 1 2 2 0 + y 1 0 2 0 2 + 2 * y 1 0 2 1 1 + 11 * y 1 0 2 2 0 + 2 * y 1 1 1 2 0 + y 1 2 0 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10221 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 2 2 1 = 3 * y 0 1 2 2 1 + 3 * y 1 0 2 1 2 + 13 * y 1 0 2 2 1 + 2 * y 1 1 1 2 1 + y 1 2 0 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_10222 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 0 2 2 2 = 3 * y 0 1 2 2 2 + 16 * y 1 0 2 2 2 + 2 * y 1 1 1 2 2 + y 1 2 0 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11000 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 0 0 0 = 2 * y 0 2 0 0 0 + 3 * y 1 0 1 0 0 + 19 * y 1 1 0 0 0 + 2 * y 2 0 0 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11001 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 0 0 1 = 2 * y 0 2 0 0 1 + 3 * y 1 0 1 0 1 + 16 * y 1 1 0 0 1 + 3 * y 1 1 0 1 0 + 2 * y 2 0 0 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11002 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 0 0 2 = 2 * y 0 2 0 0 2 + 3 * y 1 0 1 0 2 + 14 * y 1 1 0 0 2 + 2 * y 1 1 0 1 1 + y 1 1 0 2 0 + 2 * y 2 0 0 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11010 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 0 1 0 = 2 * y 0 2 0 1 0 + 3 * y 1 0 1 1 0 + 3 * y 1 1 0 0 1 + 13 * y 1 1 0 1 0 + 3 * y 1 1 1 0 0 + 2 * y 2 0 0 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11011 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 0 1 1 = 2 * y 0 2 0 1 1 + 3 * y 1 0 1 1 1 + 2 * y 1 1 0 0 2 + 14 * y 1 1 0 1 1 + 2 * y 1 1 0 2 0 + 3 * y 1 1 1 0 1 + 2 * y 2 0 0 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11012 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 0 1 2 = 2 * y 0 2 0 1 2 + 3 * y 1 0 1 1 2 + 13 * y 1 1 0 1 2 + 3 * y 1 1 0 2 1 + 3 * y 1 1 1 0 2 + 2 * y 2 0 0 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11020 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 0 2 0 = 2 * y 0 2 0 2 0 + 3 * y 1 0 1 2 0 + y 1 1 0 0 2 + 2 * y 1 1 0 1 1 + 9 * y 1 1 0 2 0 + 2 * y 1 1 1 1 0 + y 1 1 2 0 0 + 2 * y 2 0 0 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11021 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 0 2 1 = 2 * y 0 2 0 2 1 + 3 * y 1 0 1 2 1 + 3 * y 1 1 0 1 2 + 11 * y 1 1 0 2 1 + 2 * y 1 1 1 1 1 + y 1 1 2 0 1 + 2 * y 2 0 0 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11022 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 0 2 2 = 2 * y 0 2 0 2 2 + 3 * y 1 0 1 2 2 + 14 * y 1 1 0 2 2 + 2 * y 1 1 1 1 2 + y 1 1 2 0 2 + 2 * y 2 0 0 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11100 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 1 0 0 = 2 * y 0 2 1 0 0 + 2 * y 1 0 2 0 0 + 3 * y 1 1 0 1 0 + 17 * y 1 1 1 0 0 + 2 * y 1 2 0 0 0 + 2 * y 2 0 1 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11101 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 1 0 1 = 2 * y 0 2 1 0 1 + 2 * y 1 0 2 0 1 + 3 * y 1 1 0 1 1 + 14 * y 1 1 1 0 1 + 3 * y 1 1 1 1 0 + 2 * y 1 2 0 0 1 + 2 * y 2 0 1 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11102 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 1 0 2 = 2 * y 0 2 1 0 2 + 2 * y 1 0 2 0 2 + 3 * y 1 1 0 1 2 + 12 * y 1 1 1 0 2 + 2 * y 1 1 1 1 1 + y 1 1 1 2 0 + 2 * y 1 2 0 0 2 + 2 * y 2 0 1 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11110 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 1 1 0 = 2 * y 0 2 1 1 0 + 2 * y 1 0 2 1 0 + 2 * y 1 1 0 2 0 + 3 * y 1 1 1 0 1 + 15 * y 1 1 1 1 0 + 2 * y 1 1 2 0 0 + 2 * y 1 2 0 1 0 + 2 * y 2 0 1 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11111 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 1 1 1 = 2 * y 0 2 1 1 1 + 2 * y 1 0 2 1 1 + 2 * y 1 1 0 2 1 + 2 * y 1 1 1 0 2 + 16 * y 1 1 1 1 1 + 2 * y 1 1 1 2 0 + 2 * y 1 1 2 0 1 + 2 * y 1 2 0 1 1 + 2 * y 2 0 1 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11112 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 1 1 2 = 2 * y 0 2 1 1 2 + 2 * y 1 0 2 1 2 + 2 * y 1 1 0 2 2 + 15 * y 1 1 1 1 2 + 3 * y 1 1 1 2 1 + 2 * y 1 1 2 0 2 + 2 * y 1 2 0 1 2 + 2 * y 2 0 1 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11120 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 1 2 0 = 2 * y 0 2 1 2 0 + 2 * y 1 0 2 2 0 + y 1 1 1 0 2 + 2 * y 1 1 1 1 1 + 12 * y 1 1 1 2 0 + 3 * y 1 1 2 1 0 + 2 * y 1 2 0 2 0 + 2 * y 2 0 1 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11121 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 1 2 1 = 2 * y 0 2 1 2 1 + 2 * y 1 0 2 2 1 + 3 * y 1 1 1 1 2 + 14 * y 1 1 1 2 1 + 3 * y 1 1 2 1 1 + 2 * y 1 2 0 2 1 + 2 * y 2 0 1 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11122 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 1 2 2 = 2 * y 0 2 1 2 2 + 2 * y 1 0 2 2 2 + 17 * y 1 1 1 2 2 + 3 * y 1 1 2 1 2 + 2 * y 1 2 0 2 2 + 2 * y 2 0 1 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11200 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 2 0 0 = 2 * y 0 2 2 0 0 + y 1 1 0 2 0 + 2 * y 1 1 1 1 0 + 14 * y 1 1 2 0 0 + 3 * y 1 2 1 0 0 + 2 * y 2 0 2 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11201 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 2 0 1 = 2 * y 0 2 2 0 1 + y 1 1 0 2 1 + 2 * y 1 1 1 1 1 + 11 * y 1 1 2 0 1 + 3 * y 1 1 2 1 0 + 3 * y 1 2 1 0 1 + 2 * y 2 0 2 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11202 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 2 0 2 = 2 * y 0 2 2 0 2 + y 1 1 0 2 2 + 2 * y 1 1 1 1 2 + 9 * y 1 1 2 0 2 + 2 * y 1 1 2 1 1 + y 1 1 2 2 0 + 3 * y 1 2 1 0 2 + 2 * y 2 0 2 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11210 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 2 1 0 = 2 * y 0 2 2 1 0 + 3 * y 1 1 1 2 0 + 3 * y 1 1 2 0 1 + 13 * y 1 1 2 1 0 + 3 * y 1 2 1 1 0 + 2 * y 2 0 2 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11211 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 2 1 1 = 2 * y 0 2 2 1 1 + 3 * y 1 1 1 2 1 + 2 * y 1 1 2 0 2 + 14 * y 1 1 2 1 1 + 2 * y 1 1 2 2 0 + 3 * y 1 2 1 1 1 + 2 * y 2 0 2 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11212 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 2 1 2 = 2 * y 0 2 2 1 2 + 3 * y 1 1 1 2 2 + 13 * y 1 1 2 1 2 + 3 * y 1 1 2 2 1 + 3 * y 1 2 1 1 2 + 2 * y 2 0 2 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11220 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 2 2 0 = 2 * y 0 2 2 2 0 + y 1 1 2 0 2 + 2 * y 1 1 2 1 1 + 14 * y 1 1 2 2 0 + 3 * y 1 2 1 2 0 + 2 * y 2 0 2 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11221 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 2 2 1 = 2 * y 0 2 2 2 1 + 3 * y 1 1 2 1 2 + 16 * y 1 1 2 2 1 + 3 * y 1 2 1 2 1 + 2 * y 2 0 2 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_11222 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 1 2 2 2 = 2 * y 0 2 2 2 2 + 19 * y 1 1 2 2 2 + 3 * y 1 2 1 2 2 + 2 * y 2 0 2 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12000 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 0 0 0 = y 1 0 2 0 0 + 2 * y 1 1 1 0 0 + 16 * y 1 2 0 0 0 + 3 * y 2 1 0 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12001 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 0 0 1 = y 1 0 2 0 1 + 2 * y 1 1 1 0 1 + 13 * y 1 2 0 0 1 + 3 * y 1 2 0 1 0 + 3 * y 2 1 0 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12002 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 0 0 2 = y 1 0 2 0 2 + 2 * y 1 1 1 0 2 + 11 * y 1 2 0 0 2 + 2 * y 1 2 0 1 1 + y 1 2 0 2 0 + 3 * y 2 1 0 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12010 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 0 1 0 = y 1 0 2 1 0 + 2 * y 1 1 1 1 0 + 3 * y 1 2 0 0 1 + 10 * y 1 2 0 1 0 + 3 * y 1 2 1 0 0 + 3 * y 2 1 0 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12011 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 0 1 1 = y 1 0 2 1 1 + 2 * y 1 1 1 1 1 + 2 * y 1 2 0 0 2 + 11 * y 1 2 0 1 1 + 2 * y 1 2 0 2 0 + 3 * y 1 2 1 0 1 + 3 * y 2 1 0 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12012 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 0 1 2 = y 1 0 2 1 2 + 2 * y 1 1 1 1 2 + 10 * y 1 2 0 1 2 + 3 * y 1 2 0 2 1 + 3 * y 1 2 1 0 2 + 3 * y 2 1 0 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12020 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 0 2 0 = y 1 0 2 2 0 + 2 * y 1 1 1 2 0 + y 1 2 0 0 2 + 2 * y 1 2 0 1 1 + 6 * y 1 2 0 2 0 + 2 * y 1 2 1 1 0 + y 1 2 2 0 0 + 3 * y 2 1 0 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12021 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 0 2 1 = y 1 0 2 2 1 + 2 * y 1 1 1 2 1 + 3 * y 1 2 0 1 2 + 8 * y 1 2 0 2 1 + 2 * y 1 2 1 1 1 + y 1 2 2 0 1 + 3 * y 2 1 0 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12022 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 0 2 2 = y 1 0 2 2 2 + 2 * y 1 1 1 2 2 + 11 * y 1 2 0 2 2 + 2 * y 1 2 1 1 2 + y 1 2 2 0 2 + 3 * y 2 1 0 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12100 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 1 0 0 = 3 * y 1 1 2 0 0 + 3 * y 1 2 0 1 0 + 15 * y 1 2 1 0 0 + 3 * y 2 1 1 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12101 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 1 0 1 = 3 * y 1 1 2 0 1 + 3 * y 1 2 0 1 1 + 12 * y 1 2 1 0 1 + 3 * y 1 2 1 1 0 + 3 * y 2 1 1 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12102 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 1 0 2 = 3 * y 1 1 2 0 2 + 3 * y 1 2 0 1 2 + 10 * y 1 2 1 0 2 + 2 * y 1 2 1 1 1 + y 1 2 1 2 0 + 3 * y 2 1 1 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12110 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 1 1 0 = 3 * y 1 1 2 1 0 + 2 * y 1 2 0 2 0 + 3 * y 1 2 1 0 1 + 13 * y 1 2 1 1 0 + 2 * y 1 2 2 0 0 + 3 * y 2 1 1 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12111 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 1 1 1 = 3 * y 1 1 2 1 1 + 2 * y 1 2 0 2 1 + 2 * y 1 2 1 0 2 + 14 * y 1 2 1 1 1 + 2 * y 1 2 1 2 0 + 2 * y 1 2 2 0 1 + 3 * y 2 1 1 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12112 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 1 1 2 = 3 * y 1 1 2 1 2 + 2 * y 1 2 0 2 2 + 13 * y 1 2 1 1 2 + 3 * y 1 2 1 2 1 + 2 * y 1 2 2 0 2 + 3 * y 2 1 1 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12120 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 1 2 0 = 3 * y 1 1 2 2 0 + y 1 2 1 0 2 + 2 * y 1 2 1 1 1 + 10 * y 1 2 1 2 0 + 3 * y 1 2 2 1 0 + 3 * y 2 1 1 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12121 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 1 2 1 = 3 * y 1 1 2 2 1 + 3 * y 1 2 1 1 2 + 12 * y 1 2 1 2 1 + 3 * y 1 2 2 1 1 + 3 * y 2 1 1 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12122 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 1 2 2 = 3 * y 1 1 2 2 2 + 15 * y 1 2 1 2 2 + 3 * y 1 2 2 1 2 + 3 * y 2 1 1 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12200 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 2 0 0 = y 1 2 0 2 0 + 2 * y 1 2 1 1 0 + 16 * y 1 2 2 0 0 + 3 * y 2 1 2 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12201 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 2 0 1 = y 1 2 0 2 1 + 2 * y 1 2 1 1 1 + 13 * y 1 2 2 0 1 + 3 * y 1 2 2 1 0 + 3 * y 2 1 2 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12202 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 2 0 2 = y 1 2 0 2 2 + 2 * y 1 2 1 1 2 + 11 * y 1 2 2 0 2 + 2 * y 1 2 2 1 1 + y 1 2 2 2 0 + 3 * y 2 1 2 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12210 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 2 1 0 = 3 * y 1 2 1 2 0 + 3 * y 1 2 2 0 1 + 15 * y 1 2 2 1 0 + 3 * y 2 1 2 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12211 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 2 1 1 = 3 * y 1 2 1 2 1 + 2 * y 1 2 2 0 2 + 16 * y 1 2 2 1 1 + 2 * y 1 2 2 2 0 + 3 * y 2 1 2 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12212 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 2 1 2 = 3 * y 1 2 1 2 2 + 15 * y 1 2 2 1 2 + 3 * y 1 2 2 2 1 + 3 * y 2 1 2 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12220 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 2 2 0 = y 1 2 2 0 2 + 2 * y 1 2 2 1 1 + 16 * y 1 2 2 2 0 + 3 * y 2 1 2 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12221 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 2 2 1 = 3 * y 1 2 2 1 2 + 18 * y 1 2 2 2 1 + 3 * y 2 1 2 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_12222 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 1 2 2 2 2 = 21 * y 1 2 2 2 2 + 3 * y 2 1 2 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20000 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 0 0 0 = y 0 2 0 0 0 + 2 * y 1 1 0 0 0 + 19 * y 2 0 0 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20001 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 0 0 1 = y 0 2 0 0 1 + 2 * y 1 1 0 0 1 + 16 * y 2 0 0 0 1 + 3 * y 2 0 0 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20002 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 0 0 2 = y 0 2 0 0 2 + 2 * y 1 1 0 0 2 + 14 * y 2 0 0 0 2 + 2 * y 2 0 0 1 1 + y 2 0 0 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20010 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 0 1 0 = y 0 2 0 1 0 + 2 * y 1 1 0 1 0 + 3 * y 2 0 0 0 1 + 13 * y 2 0 0 1 0 + 3 * y 2 0 1 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20011 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 0 1 1 = y 0 2 0 1 1 + 2 * y 1 1 0 1 1 + 2 * y 2 0 0 0 2 + 14 * y 2 0 0 1 1 + 2 * y 2 0 0 2 0 + 3 * y 2 0 1 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20012 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 0 1 2 = y 0 2 0 1 2 + 2 * y 1 1 0 1 2 + 13 * y 2 0 0 1 2 + 3 * y 2 0 0 2 1 + 3 * y 2 0 1 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20020 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 0 2 0 = y 0 2 0 2 0 + 2 * y 1 1 0 2 0 + y 2 0 0 0 2 + 2 * y 2 0 0 1 1 + 9 * y 2 0 0 2 0 + 2 * y 2 0 1 1 0 + y 2 0 2 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20021 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 0 2 1 = y 0 2 0 2 1 + 2 * y 1 1 0 2 1 + 3 * y 2 0 0 1 2 + 11 * y 2 0 0 2 1 + 2 * y 2 0 1 1 1 + y 2 0 2 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20022 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 0 2 2 = y 0 2 0 2 2 + 2 * y 1 1 0 2 2 + 14 * y 2 0 0 2 2 + 2 * y 2 0 1 1 2 + y 2 0 2 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20100 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 1 0 0 = y 0 2 1 0 0 + 2 * y 1 1 1 0 0 + 3 * y 2 0 0 1 0 + 13 * y 2 0 1 0 0 + 3 * y 2 1 0 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20101 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 1 0 1 = y 0 2 1 0 1 + 2 * y 1 1 1 0 1 + 3 * y 2 0 0 1 1 + 10 * y 2 0 1 0 1 + 3 * y 2 0 1 1 0 + 3 * y 2 1 0 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20102 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 1 0 2 = y 0 2 1 0 2 + 2 * y 1 1 1 0 2 + 3 * y 2 0 0 1 2 + 8 * y 2 0 1 0 2 + 2 * y 2 0 1 1 1 + y 2 0 1 2 0 + 3 * y 2 1 0 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20110 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 1 1 0 = y 0 2 1 1 0 + 2 * y 1 1 1 1 0 + 2 * y 2 0 0 2 0 + 3 * y 2 0 1 0 1 + 11 * y 2 0 1 1 0 + 2 * y 2 0 2 0 0 + 3 * y 2 1 0 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20111 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 1 1 1 = y 0 2 1 1 1 + 2 * y 1 1 1 1 1 + 2 * y 2 0 0 2 1 + 2 * y 2 0 1 0 2 + 12 * y 2 0 1 1 1 + 2 * y 2 0 1 2 0 + 2 * y 2 0 2 0 1 + 3 * y 2 1 0 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20112 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 1 1 2 = y 0 2 1 1 2 + 2 * y 1 1 1 1 2 + 2 * y 2 0 0 2 2 + 11 * y 2 0 1 1 2 + 3 * y 2 0 1 2 1 + 2 * y 2 0 2 0 2 + 3 * y 2 1 0 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20120 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 1 2 0 = y 0 2 1 2 0 + 2 * y 1 1 1 2 0 + y 2 0 1 0 2 + 2 * y 2 0 1 1 1 + 8 * y 2 0 1 2 0 + 3 * y 2 0 2 1 0 + 3 * y 2 1 0 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20121 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 1 2 1 = y 0 2 1 2 1 + 2 * y 1 1 1 2 1 + 3 * y 2 0 1 1 2 + 10 * y 2 0 1 2 1 + 3 * y 2 0 2 1 1 + 3 * y 2 1 0 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20122 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 1 2 2 = y 0 2 1 2 2 + 2 * y 1 1 1 2 2 + 13 * y 2 0 1 2 2 + 3 * y 2 0 2 1 2 + 3 * y 2 1 0 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20200 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 2 0 0 = y 0 2 2 0 0 + 2 * y 1 1 2 0 0 + y 2 0 0 2 0 + 2 * y 2 0 1 1 0 + 9 * y 2 0 2 0 0 + 2 * y 2 1 1 0 0 + y 2 2 0 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20201 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 2 0 1 = y 0 2 2 0 1 + 2 * y 1 1 2 0 1 + y 2 0 0 2 1 + 2 * y 2 0 1 1 1 + 6 * y 2 0 2 0 1 + 3 * y 2 0 2 1 0 + 2 * y 2 1 1 0 1 + y 2 2 0 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20202 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 2 0 2 = y 0 2 2 0 2 + 2 * y 1 1 2 0 2 + y 2 0 0 2 2 + 2 * y 2 0 1 1 2 + 4 * y 2 0 2 0 2 + 2 * y 2 0 2 1 1 + y 2 0 2 2 0 + 2 * y 2 1 1 0 2 + y 2 2 0 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20210 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 2 1 0 = y 0 2 2 1 0 + 2 * y 1 1 2 1 0 + 3 * y 2 0 1 2 0 + 3 * y 2 0 2 0 1 + 8 * y 2 0 2 1 0 + 2 * y 2 1 1 1 0 + y 2 2 0 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20211 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 2 1 1 = y 0 2 2 1 1 + 2 * y 1 1 2 1 1 + 3 * y 2 0 1 2 1 + 2 * y 2 0 2 0 2 + 9 * y 2 0 2 1 1 + 2 * y 2 0 2 2 0 + 2 * y 2 1 1 1 1 + y 2 2 0 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20212 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 2 1 2 = y 0 2 2 1 2 + 2 * y 1 1 2 1 2 + 3 * y 2 0 1 2 2 + 8 * y 2 0 2 1 2 + 3 * y 2 0 2 2 1 + 2 * y 2 1 1 1 2 + y 2 2 0 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20220 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 2 2 0 = y 0 2 2 2 0 + 2 * y 1 1 2 2 0 + y 2 0 2 0 2 + 2 * y 2 0 2 1 1 + 9 * y 2 0 2 2 0 + 2 * y 2 1 1 2 0 + y 2 2 0 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20221 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 2 2 1 = y 0 2 2 2 1 + 2 * y 1 1 2 2 1 + 3 * y 2 0 2 1 2 + 11 * y 2 0 2 2 1 + 2 * y 2 1 1 2 1 + y 2 2 0 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_20222 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 0 2 2 2 = y 0 2 2 2 2 + 2 * y 1 1 2 2 2 + 14 * y 2 0 2 2 2 + 2 * y 2 1 1 2 2 + y 2 2 0 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21000 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 0 0 0 = 3 * y 1 2 0 0 0 + 3 * y 2 0 1 0 0 + 18 * y 2 1 0 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21001 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 0 0 1 = 3 * y 1 2 0 0 1 + 3 * y 2 0 1 0 1 + 15 * y 2 1 0 0 1 + 3 * y 2 1 0 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21002 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 0 0 2 = 3 * y 1 2 0 0 2 + 3 * y 2 0 1 0 2 + 13 * y 2 1 0 0 2 + 2 * y 2 1 0 1 1 + y 2 1 0 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21010 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 0 1 0 = 3 * y 1 2 0 1 0 + 3 * y 2 0 1 1 0 + 3 * y 2 1 0 0 1 + 12 * y 2 1 0 1 0 + 3 * y 2 1 1 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21011 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 0 1 1 = 3 * y 1 2 0 1 1 + 3 * y 2 0 1 1 1 + 2 * y 2 1 0 0 2 + 13 * y 2 1 0 1 1 + 2 * y 2 1 0 2 0 + 3 * y 2 1 1 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21012 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 0 1 2 = 3 * y 1 2 0 1 2 + 3 * y 2 0 1 1 2 + 12 * y 2 1 0 1 2 + 3 * y 2 1 0 2 1 + 3 * y 2 1 1 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21020 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 0 2 0 = 3 * y 1 2 0 2 0 + 3 * y 2 0 1 2 0 + y 2 1 0 0 2 + 2 * y 2 1 0 1 1 + 8 * y 2 1 0 2 0 + 2 * y 2 1 1 1 0 + y 2 1 2 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21021 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 0 2 1 = 3 * y 1 2 0 2 1 + 3 * y 2 0 1 2 1 + 3 * y 2 1 0 1 2 + 10 * y 2 1 0 2 1 + 2 * y 2 1 1 1 1 + y 2 1 2 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21022 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 0 2 2 = 3 * y 1 2 0 2 2 + 3 * y 2 0 1 2 2 + 13 * y 2 1 0 2 2 + 2 * y 2 1 1 1 2 + y 2 1 2 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21100 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 1 0 0 = 3 * y 1 2 1 0 0 + 2 * y 2 0 2 0 0 + 3 * y 2 1 0 1 0 + 16 * y 2 1 1 0 0 + 2 * y 2 2 0 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21101 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 1 0 1 = 3 * y 1 2 1 0 1 + 2 * y 2 0 2 0 1 + 3 * y 2 1 0 1 1 + 13 * y 2 1 1 0 1 + 3 * y 2 1 1 1 0 + 2 * y 2 2 0 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21102 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 1 0 2 = 3 * y 1 2 1 0 2 + 2 * y 2 0 2 0 2 + 3 * y 2 1 0 1 2 + 11 * y 2 1 1 0 2 + 2 * y 2 1 1 1 1 + y 2 1 1 2 0 + 2 * y 2 2 0 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21110 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 1 1 0 = 3 * y 1 2 1 1 0 + 2 * y 2 0 2 1 0 + 2 * y 2 1 0 2 0 + 3 * y 2 1 1 0 1 + 14 * y 2 1 1 1 0 + 2 * y 2 1 2 0 0 + 2 * y 2 2 0 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21111 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 1 1 1 = 3 * y 1 2 1 1 1 + 2 * y 2 0 2 1 1 + 2 * y 2 1 0 2 1 + 2 * y 2 1 1 0 2 + 15 * y 2 1 1 1 1 + 2 * y 2 1 1 2 0 + 2 * y 2 1 2 0 1 + 2 * y 2 2 0 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21112 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 1 1 2 = 3 * y 1 2 1 1 2 + 2 * y 2 0 2 1 2 + 2 * y 2 1 0 2 2 + 14 * y 2 1 1 1 2 + 3 * y 2 1 1 2 1 + 2 * y 2 1 2 0 2 + 2 * y 2 2 0 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21120 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 1 2 0 = 3 * y 1 2 1 2 0 + 2 * y 2 0 2 2 0 + y 2 1 1 0 2 + 2 * y 2 1 1 1 1 + 11 * y 2 1 1 2 0 + 3 * y 2 1 2 1 0 + 2 * y 2 2 0 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21121 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 1 2 1 = 3 * y 1 2 1 2 1 + 2 * y 2 0 2 2 1 + 3 * y 2 1 1 1 2 + 13 * y 2 1 1 2 1 + 3 * y 2 1 2 1 1 + 2 * y 2 2 0 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21122 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 1 2 2 = 3 * y 1 2 1 2 2 + 2 * y 2 0 2 2 2 + 16 * y 2 1 1 2 2 + 3 * y 2 1 2 1 2 + 2 * y 2 2 0 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21200 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 2 0 0 = 3 * y 1 2 2 0 0 + y 2 1 0 2 0 + 2 * y 2 1 1 1 0 + 13 * y 2 1 2 0 0 + 3 * y 2 2 1 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21201 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 2 0 1 = 3 * y 1 2 2 0 1 + y 2 1 0 2 1 + 2 * y 2 1 1 1 1 + 10 * y 2 1 2 0 1 + 3 * y 2 1 2 1 0 + 3 * y 2 2 1 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21202 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 2 0 2 = 3 * y 1 2 2 0 2 + y 2 1 0 2 2 + 2 * y 2 1 1 1 2 + 8 * y 2 1 2 0 2 + 2 * y 2 1 2 1 1 + y 2 1 2 2 0 + 3 * y 2 2 1 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21210 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 2 1 0 = 3 * y 1 2 2 1 0 + 3 * y 2 1 1 2 0 + 3 * y 2 1 2 0 1 + 12 * y 2 1 2 1 0 + 3 * y 2 2 1 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21211 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 2 1 1 = 3 * y 1 2 2 1 1 + 3 * y 2 1 1 2 1 + 2 * y 2 1 2 0 2 + 13 * y 2 1 2 1 1 + 2 * y 2 1 2 2 0 + 3 * y 2 2 1 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21212 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 2 1 2 = 3 * y 1 2 2 1 2 + 3 * y 2 1 1 2 2 + 12 * y 2 1 2 1 2 + 3 * y 2 1 2 2 1 + 3 * y 2 2 1 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21220 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 2 2 0 = 3 * y 1 2 2 2 0 + y 2 1 2 0 2 + 2 * y 2 1 2 1 1 + 13 * y 2 1 2 2 0 + 3 * y 2 2 1 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21221 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 2 2 1 = 3 * y 1 2 2 2 1 + 3 * y 2 1 2 1 2 + 15 * y 2 1 2 2 1 + 3 * y 2 2 1 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_21222 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 1 2 2 2 = 3 * y 1 2 2 2 2 + 18 * y 2 1 2 2 2 + 3 * y 2 2 1 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22000 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 0 0 0 = y 2 0 2 0 0 + 2 * y 2 1 1 0 0 + 19 * y 2 2 0 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22001 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 0 0 1 = y 2 0 2 0 1 + 2 * y 2 1 1 0 1 + 16 * y 2 2 0 0 1 + 3 * y 2 2 0 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22002 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 0 0 2 = y 2 0 2 0 2 + 2 * y 2 1 1 0 2 + 14 * y 2 2 0 0 2 + 2 * y 2 2 0 1 1 + y 2 2 0 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22010 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 0 1 0 = y 2 0 2 1 0 + 2 * y 2 1 1 1 0 + 3 * y 2 2 0 0 1 + 13 * y 2 2 0 1 0 + 3 * y 2 2 1 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22011 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 0 1 1 = y 2 0 2 1 1 + 2 * y 2 1 1 1 1 + 2 * y 2 2 0 0 2 + 14 * y 2 2 0 1 1 + 2 * y 2 2 0 2 0 + 3 * y 2 2 1 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22012 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 0 1 2 = y 2 0 2 1 2 + 2 * y 2 1 1 1 2 + 13 * y 2 2 0 1 2 + 3 * y 2 2 0 2 1 + 3 * y 2 2 1 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22020 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 0 2 0 = y 2 0 2 2 0 + 2 * y 2 1 1 2 0 + y 2 2 0 0 2 + 2 * y 2 2 0 1 1 + 9 * y 2 2 0 2 0 + 2 * y 2 2 1 1 0 + y 2 2 2 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22021 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 0 2 1 = y 2 0 2 2 1 + 2 * y 2 1 1 2 1 + 3 * y 2 2 0 1 2 + 11 * y 2 2 0 2 1 + 2 * y 2 2 1 1 1 + y 2 2 2 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22022 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 0 2 2 = y 2 0 2 2 2 + 2 * y 2 1 1 2 2 + 14 * y 2 2 0 2 2 + 2 * y 2 2 1 1 2 + y 2 2 2 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22100 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 1 0 0 = 3 * y 2 1 2 0 0 + 3 * y 2 2 0 1 0 + 18 * y 2 2 1 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22101 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 1 0 1 = 3 * y 2 1 2 0 1 + 3 * y 2 2 0 1 1 + 15 * y 2 2 1 0 1 + 3 * y 2 2 1 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22102 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 1 0 2 = 3 * y 2 1 2 0 2 + 3 * y 2 2 0 1 2 + 13 * y 2 2 1 0 2 + 2 * y 2 2 1 1 1 + y 2 2 1 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22110 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 1 1 0 = 3 * y 2 1 2 1 0 + 2 * y 2 2 0 2 0 + 3 * y 2 2 1 0 1 + 16 * y 2 2 1 1 0 + 2 * y 2 2 2 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22111 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 1 1 1 = 3 * y 2 1 2 1 1 + 2 * y 2 2 0 2 1 + 2 * y 2 2 1 0 2 + 17 * y 2 2 1 1 1 + 2 * y 2 2 1 2 0 + 2 * y 2 2 2 0 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22112 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 1 1 2 = 3 * y 2 1 2 1 2 + 2 * y 2 2 0 2 2 + 16 * y 2 2 1 1 2 + 3 * y 2 2 1 2 1 + 2 * y 2 2 2 0 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22120 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 1 2 0 = 3 * y 2 1 2 2 0 + y 2 2 1 0 2 + 2 * y 2 2 1 1 1 + 13 * y 2 2 1 2 0 + 3 * y 2 2 2 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22121 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 1 2 1 = 3 * y 2 1 2 2 1 + 3 * y 2 2 1 1 2 + 15 * y 2 2 1 2 1 + 3 * y 2 2 2 1 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22122 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 1 2 2 = 3 * y 2 1 2 2 2 + 18 * y 2 2 1 2 2 + 3 * y 2 2 2 1 2 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22200 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 2 0 0 = y 2 2 0 2 0 + 2 * y 2 2 1 1 0 + 19 * y 2 2 2 0 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22201 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 2 0 1 = y 2 2 0 2 1 + 2 * y 2 2 1 1 1 + 16 * y 2 2 2 0 1 + 3 * y 2 2 2 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22202 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 2 0 2 = y 2 2 0 2 2 + 2 * y 2 2 1 1 2 + 14 * y 2 2 2 0 2 + 2 * y 2 2 2 1 1 + y 2 2 2 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22210 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 2 1 0 = 3 * y 2 2 1 2 0 + 3 * y 2 2 2 0 1 + 18 * y 2 2 2 1 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22211 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 2 1 1 = 3 * y 2 2 1 2 1 + 2 * y 2 2 2 0 2 + 19 * y 2 2 2 1 1 + 2 * y 2 2 2 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22212 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 2 1 2 = 3 * y 2 2 1 2 2 + 18 * y 2 2 2 1 2 + 3 * y 2 2 2 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22220 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 2 2 0 = y 2 2 2 0 2 + 2 * y 2 2 2 1 1 + 19 * y 2 2 2 2 0 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22221 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 2 2 1 = 3 * y 2 2 2 1 2 + 21 * y 2 2 2 2 1 := by
  simp [G5, Fin.sum_univ_three]; ring
lemma G5_22222 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G5 y 2 2 2 2 2 = 24 * y 2 2 2 2 2 := by
  simp [G5, Fin.sum_univ_three]; ring

set_option maxHeartbeats 0 in
/-- Sector `Σσ = 0` of the certificate. -/
theorem sec5_0 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    0 ≤ 5 * (G5 y 0 0 0 0 0 ^ 2) -
      12 * (y 0 0 0 0 0 * G5 y 0 0 0 0 0) := by
  have e : 5 * (G5 y 0 0 0 0 0 ^ 2) -
      12 * (y 0 0 0 0 0 * G5 y 0 0 0 0 0) =
    (2592 : ℝ) * (y 0 0 0 0 0) ^ 2 := by
    simp only [G5_00000]
    ring
  rw [e]; positivity

set_option maxHeartbeats 0 in
/-- Sector `Σσ = 1` of the certificate. -/
theorem sec5_1 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    0 ≤ 5 * (G5 y 0 0 0 0 1 ^ 2 + G5 y 0 0 0 1 0 ^ 2 + G5 y 0 0 1 0 0 ^ 2 + G5 y 0 1 0 0 0 ^ 2 + G5 y 1 0 0 0 0 ^ 2) -
      12 * (y 0 0 0 0 1 * G5 y 0 0 0 0 1 + y 0 0 0 1 0 * G5 y 0 0 0 1 0 + y 0 0 1 0 0 * G5 y 0 0 1 0 0 + y 0 1 0 0 0 * G5 y 0 1 0 0 0 + y 1 0 0 0 0 * G5 y 1 0 0 0 0) := by
  have e : 5 * (G5 y 0 0 0 0 1 ^ 2 + G5 y 0 0 0 1 0 ^ 2 + G5 y 0 0 1 0 0 ^ 2 + G5 y 0 1 0 0 0 ^ 2 + G5 y 1 0 0 0 0 ^ 2) -
      12 * (y 0 0 0 0 1 * G5 y 0 0 0 0 1 + y 0 0 0 1 0 * G5 y 0 0 0 1 0 + y 0 0 1 0 0 * G5 y 0 0 1 0 0 + y 0 1 0 0 0 * G5 y 0 1 0 0 0 + y 1 0 0 0 0 * G5 y 1 0 0 0 0) =
    (3/74 : ℝ) * (222 * y 0 0 0 0 1 + 61 * y 0 0 0 1 0 + 5 * y 0 0 1 0 0) ^ 2 +
    (3/74 : ℝ) * (5 * y 0 0 1 0 0 + 61 * y 0 1 0 0 0 + 222 * y 1 0 0 0 0) ^ 2 +
    (3/2723348 : ℝ) * (12127 * y 0 0 0 1 0 + 36802 * y 0 0 1 0 0 + 12127 * y 0 1 0 0 0) ^ 2 +
    (3/2920036180139684 : ℝ) * (1072222933 * y 0 0 0 1 0 - 106213909 * y 0 1 0 0 0) ^ 2 +
    (1254023309088/1072222933 : ℝ) * (y 0 1 0 0 0) ^ 2 := by
    simp only [G5_00001, G5_00010, G5_00100, G5_01000, G5_10000]
    ring
  rw [e]; positivity

set_option maxHeartbeats 0 in
/-- Sector `Σσ = 2` of the certificate. -/
theorem sec5_2 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    0 ≤ 5 * (G5 y 0 0 0 0 2 ^ 2 + G5 y 0 0 0 1 1 ^ 2 + G5 y 0 0 0 2 0 ^ 2 + G5 y 0 0 1 0 1 ^ 2 + G5 y 0 0 1 1 0 ^ 2 + G5 y 0 0 2 0 0 ^ 2 + G5 y 0 1 0 0 1 ^ 2 + G5 y 0 1 0 1 0 ^ 2 + G5 y 0 1 1 0 0 ^ 2 + G5 y 0 2 0 0 0 ^ 2 + G5 y 1 0 0 0 1 ^ 2 + G5 y 1 0 0 1 0 ^ 2 + G5 y 1 0 1 0 0 ^ 2 + G5 y 1 1 0 0 0 ^ 2 + G5 y 2 0 0 0 0 ^ 2) -
      12 * (y 0 0 0 0 2 * G5 y 0 0 0 0 2 + y 0 0 0 1 1 * G5 y 0 0 0 1 1 + y 0 0 0 2 0 * G5 y 0 0 0 2 0 + y 0 0 1 0 1 * G5 y 0 0 1 0 1 + y 0 0 1 1 0 * G5 y 0 0 1 1 0 + y 0 0 2 0 0 * G5 y 0 0 2 0 0 + y 0 1 0 0 1 * G5 y 0 1 0 0 1 + y 0 1 0 1 0 * G5 y 0 1 0 1 0 + y 0 1 1 0 0 * G5 y 0 1 1 0 0 + y 0 2 0 0 0 * G5 y 0 2 0 0 0 + y 1 0 0 0 1 * G5 y 1 0 0 0 1 + y 1 0 0 1 0 * G5 y 1 0 0 1 0 + y 1 0 1 0 0 * G5 y 1 0 1 0 0 + y 1 1 0 0 0 * G5 y 1 1 0 0 0 + y 2 0 0 0 0 * G5 y 2 0 0 0 0) := by
  have e : 5 * (G5 y 0 0 0 0 2 ^ 2 + G5 y 0 0 0 1 1 ^ 2 + G5 y 0 0 0 2 0 ^ 2 + G5 y 0 0 1 0 1 ^ 2 + G5 y 0 0 1 1 0 ^ 2 + G5 y 0 0 2 0 0 ^ 2 + G5 y 0 1 0 0 1 ^ 2 + G5 y 0 1 0 1 0 ^ 2 + G5 y 0 1 1 0 0 ^ 2 + G5 y 0 2 0 0 0 ^ 2 + G5 y 1 0 0 0 1 ^ 2 + G5 y 1 0 0 1 0 ^ 2 + G5 y 1 0 1 0 0 ^ 2 + G5 y 1 1 0 0 0 ^ 2 + G5 y 2 0 0 0 0 ^ 2) -
      12 * (y 0 0 0 0 2 * G5 y 0 0 0 0 2 + y 0 0 0 1 1 * G5 y 0 0 0 1 1 + y 0 0 0 2 0 * G5 y 0 0 0 2 0 + y 0 0 1 0 1 * G5 y 0 0 1 0 1 + y 0 0 1 1 0 * G5 y 0 0 1 1 0 + y 0 0 2 0 0 * G5 y 0 0 2 0 0 + y 0 1 0 0 1 * G5 y 0 1 0 0 1 + y 0 1 0 1 0 * G5 y 0 1 0 1 0 + y 0 1 1 0 0 * G5 y 0 1 1 0 0 + y 0 2 0 0 0 * G5 y 0 2 0 0 0 + y 1 0 0 0 1 * G5 y 1 0 0 0 1 + y 1 0 0 1 0 * G5 y 1 0 0 1 0 + y 1 0 1 0 0 * G5 y 1 0 1 0 0 + y 1 1 0 0 0 * G5 y 1 1 0 0 0 + y 2 0 0 0 0 * G5 y 2 0 0 0 0) =
    (1/1602 : ℝ) * (1602 * y 0 0 0 0 2 + 366 * y 0 0 0 1 1 + 173 * y 0 0 0 2 0 + 30 * y 0 0 1 0 1 + 10 * y 0 0 1 1 0 + 5 * y 0 0 2 0 0) ^ 2 +
    (1/1602 : ℝ) * (5 * y 0 0 2 0 0 + 10 * y 0 1 1 0 0 + 173 * y 0 2 0 0 0 + 30 * y 1 0 1 0 0 + 366 * y 1 1 0 0 0 + 1602 * y 2 0 0 0 0) ^ 2 +
    (1/112521276 : ℝ) * (421428 * y 0 0 0 1 1 + 73819 * y 0 0 0 2 0 + 124728 * y 0 0 1 0 1 + 16745 * y 0 0 1 1 0 + 2365 * y 0 0 2 0 0 + 12015 * y 0 1 0 0 1) ^ 2 +
    (1/112521276 : ℝ) * (2365 * y 0 0 2 0 0 + 16745 * y 0 1 1 0 0 + 73819 * y 0 2 0 0 0 + 12015 * y 1 0 0 1 0 + 124728 * y 1 0 1 0 0 + 421428 * y 1 1 0 0 0) ^ 2 +
    (9/166 : ℝ) * (5 * y 0 0 1 0 1 + 51 * y 0 1 0 0 1 + 10 * y 0 1 0 1 0 + 166 * y 1 0 0 0 1 + 51 * y 1 0 0 1 0 + 5 * y 1 0 1 0 0) ^ 2 +
    (1/3548986927089954 : ℝ) * (-48711206 * y 0 0 0 2 0 + 1826313903 * y 0 0 1 0 1 + 797221142 * y 0 0 1 1 0 + 53021230 * y 0 0 2 0 0 + 751758957 * y 0 1 0 0 1 + 169624770 * y 0 1 0 1 0 - 26866035 * y 1 0 0 1 0 - 2633925 * y 1 0 1 0 0) ^ 2 +
    (1/15685950376124 : ℝ) * (702380 * y 0 0 0 2 0 + 1404760 * y 0 0 1 1 0 + 20496643 * y 0 0 2 0 0 + 4214280 * y 0 1 0 1 0 + 38481241 * y 0 1 1 0 0 + 111662849 * y 0 2 0 0 0 - 1107285 * y 1 0 0 1 0 - 3521292 * y 1 0 1 0 0) ^ 2 +
    (9/6212364067568298994 : ℝ) * (205382730 * y 0 0 0 2 0 + 1527393950 * y 0 0 1 1 0 + 5839566578 * y 0 0 2 0 0 + 1116628490 * y 0 1 0 0 1 + 9272021508 * y 0 1 0 1 0 + 27817506553 * y 0 1 1 0 0 + 2256294185 * y 1 0 0 1 0 + 10394315284 * y 1 0 1 0 0) ^ 2 +
    (1/4739201205874749898355385006941516557369188 : ℝ) * (19261938551990382281323 * y 0 0 0 2 0 + 69963702832498796796749 * y 0 0 1 1 0 + 17540706273577090511437 * y 0 0 2 0 0 - 5630997013802935575777 * y 0 1 0 0 1 + 22015006926036371921688 * y 0 1 0 1 0 + 3125533432418301316500 * y 1 0 0 1 0 - 1496551339293138554340 * y 1 0 1 0 0) ^ 2 +
    (3/168236733940278002024093477587744107714327437528 : ℝ) * (-106452732569501908953740 * y 0 0 0 2 0 - 225909368879095228867360 * y 0 0 2 0 0 - 351866985893305049597544 * y 0 1 0 0 1 + 2317384599535361691434239 * y 0 1 0 1 0 + 7213886363750195608885416 * y 1 0 0 1 0 + 2748783345617907216549719 * y 1 0 1 0 0) ^ 2 +
    (9/7707183106329085464309351220786414806543952669454 : ℝ) * (812302281945843678895845 * y 0 0 0 2 0 - 50307412952405731697377 * y 0 0 2 0 0 + 25641157238265491038555906 * y 0 1 0 0 1 + 11058545325080040915438492 * y 0 1 0 1 0 - 488040965581957945048304 * y 1 0 1 0 0) ^ 2 +
    (48/2462281751225809700932085799512287803939008444687995 : ℝ) * (19313033600713817283080461 * y 0 0 0 2 0 + 192056990902987184118737915 * y 0 0 2 0 0 - 26169538902587605575205292 * y 0 1 0 1 0 - 10530523242186516130597096 * y 1 0 1 0 0) ^ 2 +
    (27/78912526669363770234061931459323653336804555301997480 : ℝ) * (1438082738067502326480688292 * y 0 0 0 2 0 - 114492224223970192426234229 * y 0 1 0 1 0 + 25926335416281444092516803 * y 1 0 1 0 0) ^ 2 +
    (32419493995347954/125935663733572780498135929463405421266621 : ℝ) * (-12106288724941 * y 0 1 0 1 0 + 50041096047011 * y 1 0 1 0 0) ^ 2 +
    (11028693524250816/50041096047011 : ℝ) * (y 0 1 0 1 0) ^ 2 := by
    simp only [G5_00002, G5_00011, G5_00020, G5_00101, G5_00110, G5_00200, G5_01001, G5_01010, G5_01100, G5_02000, G5_10001, G5_10010, G5_10100, G5_11000, G5_20000]
    ring
  rw [e]; positivity

set_option maxHeartbeats 0 in
/-- Sector `Σσ = 3` of the certificate. -/
theorem sec5_3 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    0 ≤ 5 * (G5 y 0 0 0 1 2 ^ 2 + G5 y 0 0 0 2 1 ^ 2 + G5 y 0 0 1 0 2 ^ 2 + G5 y 0 0 1 1 1 ^ 2 + G5 y 0 0 1 2 0 ^ 2 + G5 y 0 0 2 0 1 ^ 2 + G5 y 0 0 2 1 0 ^ 2 + G5 y 0 1 0 0 2 ^ 2 + G5 y 0 1 0 1 1 ^ 2 + G5 y 0 1 0 2 0 ^ 2 + G5 y 0 1 1 0 1 ^ 2 + G5 y 0 1 1 1 0 ^ 2 + G5 y 0 1 2 0 0 ^ 2 + G5 y 0 2 0 0 1 ^ 2 + G5 y 0 2 0 1 0 ^ 2 + G5 y 0 2 1 0 0 ^ 2 + G5 y 1 0 0 0 2 ^ 2 + G5 y 1 0 0 1 1 ^ 2 + G5 y 1 0 0 2 0 ^ 2 + G5 y 1 0 1 0 1 ^ 2 + G5 y 1 0 1 1 0 ^ 2 + G5 y 1 0 2 0 0 ^ 2 + G5 y 1 1 0 0 1 ^ 2 + G5 y 1 1 0 1 0 ^ 2 + G5 y 1 1 1 0 0 ^ 2 + G5 y 1 2 0 0 0 ^ 2 + G5 y 2 0 0 0 1 ^ 2 + G5 y 2 0 0 1 0 ^ 2 + G5 y 2 0 1 0 0 ^ 2 + G5 y 2 1 0 0 0 ^ 2) -
      12 * (y 0 0 0 1 2 * G5 y 0 0 0 1 2 + y 0 0 0 2 1 * G5 y 0 0 0 2 1 + y 0 0 1 0 2 * G5 y 0 0 1 0 2 + y 0 0 1 1 1 * G5 y 0 0 1 1 1 + y 0 0 1 2 0 * G5 y 0 0 1 2 0 + y 0 0 2 0 1 * G5 y 0 0 2 0 1 + y 0 0 2 1 0 * G5 y 0 0 2 1 0 + y 0 1 0 0 2 * G5 y 0 1 0 0 2 + y 0 1 0 1 1 * G5 y 0 1 0 1 1 + y 0 1 0 2 0 * G5 y 0 1 0 2 0 + y 0 1 1 0 1 * G5 y 0 1 1 0 1 + y 0 1 1 1 0 * G5 y 0 1 1 1 0 + y 0 1 2 0 0 * G5 y 0 1 2 0 0 + y 0 2 0 0 1 * G5 y 0 2 0 0 1 + y 0 2 0 1 0 * G5 y 0 2 0 1 0 + y 0 2 1 0 0 * G5 y 0 2 1 0 0 + y 1 0 0 0 2 * G5 y 1 0 0 0 2 + y 1 0 0 1 1 * G5 y 1 0 0 1 1 + y 1 0 0 2 0 * G5 y 1 0 0 2 0 + y 1 0 1 0 1 * G5 y 1 0 1 0 1 + y 1 0 1 1 0 * G5 y 1 0 1 1 0 + y 1 0 2 0 0 * G5 y 1 0 2 0 0 + y 1 1 0 0 1 * G5 y 1 1 0 0 1 + y 1 1 0 1 0 * G5 y 1 1 0 1 0 + y 1 1 1 0 0 * G5 y 1 1 1 0 0 + y 1 2 0 0 0 * G5 y 1 2 0 0 0 + y 2 0 0 0 1 * G5 y 2 0 0 0 1 + y 2 0 0 1 0 * G5 y 2 0 0 1 0 + y 2 0 1 0 0 * G5 y 2 0 1 0 0 + y 2 1 0 0 0 * G5 y 2 1 0 0 0) := by
  have e : 5 * (G5 y 0 0 0 1 2 ^ 2 + G5 y 0 0 0 2 1 ^ 2 + G5 y 0 0 1 0 2 ^ 2 + G5 y 0 0 1 1 1 ^ 2 + G5 y 0 0 1 2 0 ^ 2 + G5 y 0 0 2 0 1 ^ 2 + G5 y 0 0 2 1 0 ^ 2 + G5 y 0 1 0 0 2 ^ 2 + G5 y 0 1 0 1 1 ^ 2 + G5 y 0 1 0 2 0 ^ 2 + G5 y 0 1 1 0 1 ^ 2 + G5 y 0 1 1 1 0 ^ 2 + G5 y 0 1 2 0 0 ^ 2 + G5 y 0 2 0 0 1 ^ 2 + G5 y 0 2 0 1 0 ^ 2 + G5 y 0 2 1 0 0 ^ 2 + G5 y 1 0 0 0 2 ^ 2 + G5 y 1 0 0 1 1 ^ 2 + G5 y 1 0 0 2 0 ^ 2 + G5 y 1 0 1 0 1 ^ 2 + G5 y 1 0 1 1 0 ^ 2 + G5 y 1 0 2 0 0 ^ 2 + G5 y 1 1 0 0 1 ^ 2 + G5 y 1 1 0 1 0 ^ 2 + G5 y 1 1 1 0 0 ^ 2 + G5 y 1 2 0 0 0 ^ 2 + G5 y 2 0 0 0 1 ^ 2 + G5 y 2 0 0 1 0 ^ 2 + G5 y 2 0 1 0 0 ^ 2 + G5 y 2 1 0 0 0 ^ 2) -
      12 * (y 0 0 0 1 2 * G5 y 0 0 0 1 2 + y 0 0 0 2 1 * G5 y 0 0 0 2 1 + y 0 0 1 0 2 * G5 y 0 0 1 0 2 + y 0 0 1 1 1 * G5 y 0 0 1 1 1 + y 0 0 1 2 0 * G5 y 0 0 1 2 0 + y 0 0 2 0 1 * G5 y 0 0 2 0 1 + y 0 0 2 1 0 * G5 y 0 0 2 1 0 + y 0 1 0 0 2 * G5 y 0 1 0 0 2 + y 0 1 0 1 1 * G5 y 0 1 0 1 1 + y 0 1 0 2 0 * G5 y 0 1 0 2 0 + y 0 1 1 0 1 * G5 y 0 1 1 0 1 + y 0 1 1 1 0 * G5 y 0 1 1 1 0 + y 0 1 2 0 0 * G5 y 0 1 2 0 0 + y 0 2 0 0 1 * G5 y 0 2 0 0 1 + y 0 2 0 1 0 * G5 y 0 2 0 1 0 + y 0 2 1 0 0 * G5 y 0 2 1 0 0 + y 1 0 0 0 2 * G5 y 1 0 0 0 2 + y 1 0 0 1 1 * G5 y 1 0 0 1 1 + y 1 0 0 2 0 * G5 y 1 0 0 2 0 + y 1 0 1 0 1 * G5 y 1 0 1 0 1 + y 1 0 1 1 0 * G5 y 1 0 1 1 0 + y 1 0 2 0 0 * G5 y 1 0 2 0 0 + y 1 1 0 0 1 * G5 y 1 1 0 0 1 + y 1 1 0 1 0 * G5 y 1 1 0 1 0 + y 1 1 1 0 0 * G5 y 1 1 1 0 0 + y 1 2 0 0 0 * G5 y 1 2 0 0 0 + y 2 0 0 0 1 * G5 y 2 0 0 0 1 + y 2 0 0 1 0 * G5 y 2 0 0 1 0 + y 2 0 1 0 0 * G5 y 2 0 1 0 0 + y 2 1 0 0 0 * G5 y 2 1 0 0 0) =
    (1/166 : ℝ) * (498 * y 0 0 0 1 2 + 158 * y 0 0 0 2 1 + 143 * y 0 0 1 0 2 + 20 * y 0 0 1 1 1 + 5 * y 0 0 1 2 0 + 5 * y 0 0 2 0 1 + 15 * y 0 1 0 0 2) ^ 2 +
    (1/166 : ℝ) * (5 * y 0 2 1 0 0 + 5 * y 1 0 2 0 0 + 20 * y 1 1 1 0 0 + 158 * y 1 2 0 0 0 + 15 * y 2 0 0 1 0 + 143 * y 2 0 1 0 0 + 498 * y 2 1 0 0 0) ^ 2 +
    (1/1158 : ℝ) * (45 * y 0 0 1 0 2 + 399 * y 0 1 0 0 2 + 60 * y 0 1 0 1 1 + 30 * y 0 1 0 2 0 + 1158 * y 1 0 0 0 2 + 306 * y 1 0 0 1 1 + 143 * y 1 0 0 2 0 + 30 * y 1 0 1 0 1 + 10 * y 1 0 1 1 0 + 5 * y 1 0 2 0 0) ^ 2 +
    (1/1158 : ℝ) * (5 * y 0 0 2 0 1 + 10 * y 0 1 1 0 1 + 143 * y 0 2 0 0 1 + 30 * y 0 2 0 1 0 + 30 * y 1 0 1 0 1 + 306 * y 1 1 0 0 1 + 60 * y 1 1 0 1 0 + 1158 * y 2 0 0 0 1 + 399 * y 2 0 0 1 0 + 45 * y 2 0 1 0 0) ^ 2 +
    (1/6941456 : ℝ) * (83632 * y 0 0 0 2 1 - 5902 * y 0 0 1 0 2 + 24648 * y 0 0 1 1 1 + 1265 * y 0 0 1 2 0 + 11474 * y 0 0 2 0 1 + 1245 * y 0 0 2 1 0 - 1185 * y 0 1 0 0 2 + 2490 * y 0 1 0 1 1 + 830 * y 0 1 1 0 1 + 415 * y 0 2 0 0 1) ^ 2 +
    (1/6941456 : ℝ) * (1245 * y 0 1 2 0 0 + 1265 * y 0 2 1 0 0 + 415 * y 1 0 0 2 0 + 830 * y 1 0 1 1 0 + 11474 * y 1 0 2 0 0 + 2490 * y 1 1 0 1 0 + 24648 * y 1 1 1 0 0 + 83632 * y 1 2 0 0 0 - 1185 * y 2 0 0 1 0 - 5902 * y 2 0 1 0 0) ^ 2 +
    (1/139456652712 : ℝ) * (3028818 * y 0 0 1 0 2 + 13340028 * y 0 0 1 1 1 + 2936589 * y 0 0 1 2 0 + 2348546 * y 0 0 2 0 1 + 581025 * y 0 0 2 1 0 + 652335 * y 0 1 0 0 2 + 4235526 * y 0 1 0 1 1 + 627240 * y 0 1 0 2 0 + 648700 * y 0 1 1 0 1 + 89135 * y 0 2 0 0 1 + 470430 * y 1 0 0 1 1) ^ 2 +
    (1/139456652712 : ℝ) * (581025 * y 0 1 2 0 0 + 627240 * y 0 2 0 1 0 + 2936589 * y 0 2 1 0 0 + 89135 * y 1 0 0 2 0 + 648700 * y 1 0 1 1 0 + 2348546 * y 1 0 2 0 0 + 470430 * y 1 1 0 0 1 + 4235526 * y 1 1 0 1 0 + 13340028 * y 1 1 1 0 0 + 652335 * y 2 0 0 1 0 + 3028818 * y 2 0 1 0 0) ^ 2 +
    (1/26075027051863504 : ℝ) * (420889326 * y 0 0 1 0 2 + 4397952603 * y 0 0 1 2 0 + 78879374 * y 0 0 2 0 1 + 2024946647 * y 0 0 2 1 0 + 95026605 * y 0 1 0 0 2 - 175749066 * y 0 1 0 1 1 + 1575854432 * y 0 1 0 2 0 - 81885050 * y 0 1 1 0 1 + 355734080 * y 0 1 1 1 0 + 88933520 * y 0 1 2 0 0 - 11576635 * y 0 2 0 0 1 + 88933520 * y 0 2 0 1 0 - 58731780 * y 1 0 0 1 1 + 266800560 * y 1 0 0 2 0) ^ 2 +
    (1/26075027051863504 : ℝ) * (88933520 * y 0 0 2 1 0 + 88933520 * y 0 1 0 2 0 + 355734080 * y 0 1 1 1 0 + 2024946647 * y 0 1 2 0 0 + 266800560 * y 0 2 0 0 1 + 1575854432 * y 0 2 0 1 0 + 4397952603 * y 0 2 1 0 0 - 11576635 * y 1 0 0 2 0 - 81885050 * y 1 0 1 1 0 + 78879374 * y 1 0 2 0 0 - 58731780 * y 1 1 0 0 1 - 175749066 * y 1 1 0 1 0 + 95026605 * y 2 0 0 1 0 + 420889326 * y 2 0 1 0 0) ^ 2 +
    (1/58451992201236831479144148 : ℝ) * (-8309168016435 * y 0 0 1 0 2 - 4219523224941 * y 0 0 2 0 1 - 1257609960891 * y 0 0 2 1 0 + 58448564945658 * y 0 1 0 0 2 + 206591628349236 * y 0 1 0 1 1 + 52630642095022 * y 0 1 0 2 0 + 94344171043347 * y 0 1 1 0 1 + 19069163196305 * y 0 1 1 1 0 + 2998947356620 * y 0 1 2 0 0 + 7657897624755 * y 0 2 0 0 1 + 169597848690 * y 0 2 0 1 0 + 104250633972042 * y 1 0 0 1 1 + 15388533186220 * y 1 0 0 2 0 + 25024350311070 * y 1 0 1 0 1 - 146598420100 * y 1 0 1 1 0 - 73299210050 * y 1 0 2 0 0) ^ 2 +
    (1/715034121821231152607811221454 : ℝ) * (10920864585101874 * y 0 0 1 0 2 - 190993950828379 * y 0 0 2 0 1 - 297058134341199 * y 0 0 2 1 0 + 20766595264329609 * y 0 1 0 0 2 + 1424058543946876 * y 0 1 0 2 0 - 2304631072710467 * y 0 1 1 0 1 - 356868640614595 * y 0 1 1 1 0 + 57746606810260 * y 0 1 2 0 0 - 274125022897705 * y 0 2 0 0 1 - 16998808571340 * y 0 2 0 1 0 - 5222162613293790 * y 1 0 0 1 1 - 1226877682919039 * y 1 0 0 2 0 - 1217501988064860 * y 1 0 1 0 1 - 113591171293330 * y 1 0 1 1 0 - 56795585646665 * y 1 0 2 0 0) ^ 2 +
    (1/332345587919467035222715017504255804 : ℝ) * (12002891555735576517 * y 0 0 1 0 2 - 678783994412357771 * y 0 0 2 0 1 - 689116161158243493 * y 0 0 2 1 0 - 678196991421854998 * y 0 1 0 2 0 + 1011998138688988199 * y 0 1 1 0 1 + 66984992615795425 * y 0 1 1 1 0 - 52364557742165980 * y 0 1 2 0 0 + 107410076862016345 * y 0 2 0 0 1 - 31891472154727230 * y 0 2 0 1 0 + 2032869253644121830 * y 1 0 0 1 1 + 306303018901947338 * y 1 0 0 2 0 + 581095352838204570 * y 1 0 1 0 1 + 36700416006346960 * y 1 0 1 1 0 + 18350208003173480 * y 1 0 2 0 0) ^ 2 +
    (1/1174656445740162726269819121699068899578 : ℝ) * (2901238947762397686 * y 0 0 2 0 1 + 7875768269934839046 * y 0 0 2 1 0 - 29507883106504401312 * y 0 1 0 2 0 - 118496741730334129467 * y 0 1 1 0 1 - 41410156544430345780 * y 0 1 1 1 0 - 5037030032517629520 * y 0 1 2 0 0 - 19026125727313179780 * y 0 2 0 0 1 - 35716035490822140 * y 0 2 0 1 0 + 1027576782061149537357 * y 1 0 0 1 1 + 206373845977339059650 * y 1 0 0 2 0 + 364653202352859459876 * y 1 0 1 0 1 + 70376827722148655830 * y 1 0 1 1 0 + 9467931955926663950 * y 1 0 2 0 0 + 51440963810295327930 * y 1 1 0 0 1) ^ 2 +
    (1/42570969498708560429889192760155728127457322399813578035619241375706 : ℝ) * (1657533459093556399455610569428710 * y 0 0 2 0 1 - 28023827220849824247876387391740 * y 0 0 2 1 0 + 289290419658815271459474503725080 * y 0 1 0 2 0 + 13092246313895652526075216960500260 * y 0 1 1 0 1 + 506795722192795638268468914156600 * y 0 1 1 1 0 + 546901860806860576589266917905160 * y 0 1 2 0 0 + 42572981620425008972857241312451370 * y 0 2 0 0 1 + 10371127516825924358320945663151760 * y 0 2 0 1 0 - 1815044489386357810933171695403650 * y 1 0 0 2 0 + 69797037254437289504591166371027676 * y 1 0 1 0 1 + 16386992291406988402023376806266235 * y 1 0 1 1 0 - 1581479352088186511473768139054340 * y 1 0 2 0 0 + 219636198383823892275667306464331659 * y 1 1 0 0 1 + 71417020656550449576938877048381996 * y 1 1 0 1 0 - 9191511197891730239446445397934872 * y 2 0 0 1 0 - 4101394520076872612879967969374010 * y 2 0 1 0 0) ^ 2 +
    (1/1013177195033091584054301331362620032105033211954000469956218693197288221998 : ℝ) * (61933198688913873624570603982715670160 * y 0 0 2 0 1 + 233528747173852334507536559411819262022 * y 0 0 2 1 0 + 170064376738965483051238883460573226302 * y 0 1 0 2 0 + 341982130270290235321401536411212696073 * y 0 1 1 0 1 + 988495523657964079809269585537797130969 * y 0 1 1 1 0 + 231681793310807053480284599689663295472 * y 0 1 2 0 0 + 53999215783506697126466865396139532020 * y 0 2 0 0 1 + 187677619852889581794398264429118767172 * y 0 2 0 1 0 + 59571805089714534334097830406940103580 * y 1 0 0 2 0 + 95461077888432287137605833999250816750 * y 1 0 1 0 1 + 381684879384018630745414371456235428598 * y 1 0 1 1 0 + 60748206279448908954746503408287592460 * y 1 0 2 0 0 + 68209113242260439664394100185017839470 * y 1 1 0 1 0 + 9033053021876979523669728368050845620 * y 2 0 0 1 0 - 5835400041130496452096890435973947840 * y 2 0 1 0 0) ^ 2 +
    (1/6210438657856003369466107745621876143612735348486532886993244193663639729775137484 : ℝ) * (-71495952824870844520420715275538886932595 * y 0 0 2 0 1 - 172387177259636090024278044322549504553934 * y 0 0 2 1 0 - 5803181759410509731308865342165147113524 * y 0 1 0 2 0 - 109762164690077612188163936128443582357666 * y 0 1 1 0 1 - 70157809824325458539007485533576196897259 * y 0 1 2 0 0 - 103165832224290085213988764507263583349115 * y 0 2 0 0 1 - 37542446016462758666850608332320189139434 * y 0 2 0 1 0 + 563343707258704953096500304372517979175127 * y 1 0 0 2 0 + 752846204881390044832626729086831104866333 * y 1 0 1 0 1 + 2094239346299396635811019053386449411171812 * y 1 0 1 1 0 + 566565659582747714765332331449422317929897 * y 1 0 2 0 0 + 831112253434685647880401610465376596221593 * y 1 1 0 1 0 + 81672093978522255784031585958748479164085 * y 2 0 0 1 0 - 24567241166911065466218273867384846885600 * y 2 0 1 0 0) ^ 2 +
    (1/2887750711482977445695489608506003814846719288956806033402665256156936099048662650613692 : ℝ) * (-2045782522647642443323935621471241320403765 * y 0 0 2 0 1 + 10167170703034741300492636643479566128385810 * y 0 0 2 1 0 - 3563450878361673019265857737597218178450120 * y 0 1 0 2 0 - 4658327668979097439977104800998217874645630 * y 0 1 1 0 1 - 22847734765523260417068991562504970682372755 * y 0 1 2 0 0 - 21313311538153672797860017362335055620775733 * y 0 2 0 0 1 + 199048865053149604327652311309106641409030746 * y 0 2 0 1 0 - 18084429874199520755077606095180708687111585 * y 1 0 0 2 0 - 12604159027756473362837061293881114401069951 * y 1 0 1 0 1 - 37905976831612642548705965715996769458253035 * y 1 0 2 0 0 + 440756316589022124776811007717236586360191281 * y 1 1 0 1 0 + 1378901946707164407242542325462850998556429991 * y 2 0 0 1 0 + 645765845280111986535727667403634937480489238 * y 2 0 1 0 0) ^ 2 +
    (3/1494860827634763678082517292341230171716496706675790291374913469032306921989408187729994017728 : ℝ) * (-13916759015998895576448729944395524700547641190 * y 0 0 2 0 1 - 45105238568380433753173234758638178903436018978 * y 0 0 2 1 0 + 53946602613498379429648177189169147006020384214 * y 0 1 0 2 0 - 49979936854335902495612072371445724194093100052 * y 0 1 1 0 1 + 542047544136300108459514916756496436165313967904 * y 0 1 2 0 0 - 32490772719256518891273787309874890715796497730 * y 0 2 0 0 1 - 93954725491084838785606455852472117392435170672 * y 0 2 0 1 0 + 20598965895681051603638040727362219927499461728 * y 1 0 0 2 0 - 12732760255448437348166321928673665521526334963 * y 1 0 1 0 1 + 274229525688748803243967791734731607739388579336 * y 1 0 2 0 0 - 7430923662512625165502790078067755728334278611 * y 1 1 0 1 0 - 21168320346885813783331749952392897240601307952 * y 2 0 1 0 0) ^ 2 +
    (1/18916366554341498875144996360003624008685971859981466053734156444951629630492896352397277476958912 : ℝ) * (51842043232058221522832077727903750737020927859286 * y 0 0 2 0 1 + 104693952176185304491972136544896466828357738542034 * y 0 0 2 1 0 - 17028051255055479734441372665929232982072482591014 * y 0 1 0 2 0 - 3414388702852783817200502414990823418157802215180 * y 0 1 1 0 1 + 2131400916808711951489452324016549761334898005010 * y 0 2 0 0 1 + 8519273782766448889124969476464242014626368199120 * y 0 2 0 1 0 - 3211380366296325000271345257507375517953766730016 * y 1 0 0 2 0 - 609874236790723408841425960270679222294031793989 * y 1 0 1 0 1 + 4762934047162554456921264854014558439117790232920 * y 1 0 2 0 0 + 2849376523135679894073399745215723357173780249115 * y 1 1 0 1 0 - 897073012609671890831267198404188595555603899888 * y 2 0 1 0 0) ^ 2 +
    (1/170126188375867283151886973106507995809450657564027433206402243402822113916747604478989659654789839512 : ℝ) * (3624902504396286351937822892157457410458861128184432 * y 0 0 2 0 1 - 1299971233742034426119215977713010992077757018993760 * y 0 1 0 2 0 + 9749914957240433176112051112269044197354052005891208 * y 0 1 1 0 1 + 3013842424217114624999505714558502681150847008623284 * y 0 2 0 0 1 - 261397691326670266550480348864262168989799635714238 * y 0 2 0 1 0 - 282744079535859396886104592180621668350958954316344 * y 1 0 0 2 0 + 5019267171005962031953041757097658090761619066507381 * y 1 0 1 0 1 + 333875322915456564522696505273281953236671902005560 * y 1 0 2 0 0 - 529327522666590100988913955148425827327964225559895 * y 1 1 0 1 0 + 20323165550390745172356394408626639401827721187054 * y 2 0 1 0 0) ^ 2 +
    (3/8183866572050233974583058348079067112278918799358018294916883843261048037688155515360527237972660577848 : ℝ) * (149423063615681929536779507399165746921380272994600 * y 0 0 2 0 1 + 153622403983230692425178824189349050504569103790876 * y 0 1 0 2 0 - 211414776036048357933729923481906457970460132797768 * y 0 2 0 0 1 - 4361277135598687255710173148251565115599196325450270 * y 0 2 0 1 0 + 448897752985617888279854051062187140627492180793620 * y 1 0 0 2 0 + 830729295405592120644180879146053835955215987904805 * y 1 0 1 0 1 - 315773663866524068686852672566530030887499947835620 * y 1 0 2 0 0 - 9091179162442839607099141557717344649721770502656303 * y 1 1 0 1 0 + 35253886575785608979315153092643170505512922483800902 * y 2 0 1 0 0) ^ 2 +
    (3/28074544272576294946373102169292428128105543663645351607759589793309219676511794972280319723538703717082632 : ℝ) * (83949581287630347911591995186629149371805705242867915 * y 0 0 2 0 1 + 945146561655947400155573024094272448887006260478881459 * y 0 1 0 2 0 + 71325913182759695122865408386508689485516580943315268 * y 0 2 0 0 1 - 4462725191744784031745184430303285998515048479451563 * y 0 2 0 1 0 + 2047765290137525818268013430897967096884152225957100584 * y 1 0 0 2 0 - 362674656485405206031791157217776309423524978098515565 * y 1 0 1 0 1 + 220644476278006063698982040722509953571683168062474349 * y 1 0 2 0 0 - 206203979249712357464572538336374758498231664562206281 * y 1 1 0 1 0) ^ 2 +
    (1/159061934856166437395859846125770570157099495405272377928401310393270383004787516892648929794814256609889000 : ℝ) * (724716584844085249334742106473791081517046335716374207 * y 0 0 2 0 1 + 86815122220577969011569458352740076597253720039777255 * y 0 1 0 2 0 + 8388993136665712354753392008664127229345179066703455500 * y 0 2 0 0 1 + 3923051125054991632929565138778897691876031354817320865 * y 0 2 0 1 0 - 1726519669118927900385808420643873050576736332722335493 * y 1 0 1 0 1 + 313373105244935213661236690474795905286978690948600441 * y 1 0 2 0 0 + 110562924483336843348949622261267471122274427031384191 * y 1 1 0 1 0) ^ 2 +
    (2/32696060403327019392387480024567774628608800251721728284797960815371300679401212406709313537475727754703625 : ℝ) * (50340051681591157391636055225238532399298022398804011 * y 0 0 2 0 1 + 68534926501401122483637112963128824074043820340673615 * y 0 1 0 2 0 + 710535945857197317938795552871402014211822399115179895 * y 0 2 0 1 0 - 792309163756122511401057370145174710468961337532808214 * y 1 0 1 0 1 - 507369155475572305262828342314533568559875288072541357 * y 1 0 2 0 0 + 2525576883446695531075834974810086841930468006155356518 * y 1 1 0 1 0) ^ 2 +
    (6/914541914631837244778968759550928204146253292106276471522463038824699610235269101227147890405657600124695015 : ℝ) * (6518017555223837979922272611530415721401729611621793765 * y 0 0 2 0 1 + 1025186843756829196814193006642909957828283846174246325 * y 0 1 0 2 0 - 533380462102702601731837820010321300377645261390329667 * y 0 2 0 1 0 - 1411830303859355409480497031927635752906160819202379620 * y 1 0 1 0 1 - 268887188389179056858795495600926534454864134971138131 * y 1 0 2 0 0) ^ 2 +
    (288/41046633002914546708721544054873116573103284444561802887049187188317357236666706168933308067533527854122284395 : ℝ) * (-475276108488397519743614770224073729013502934819282660 * y 0 1 0 2 0 + 970882145043549431332064114002041669373407802292667651 * y 0 2 0 1 0 - 1422737986503554888255734593810588202300615844017524990 * y 1 0 1 0 1 + 6297410624495463948745597106233280901109068650121718543 * y 1 0 2 0 0) ^ 2 +
    (1728/1759193989739939612110273233490153916265199318021514957 : ℝ) * (144906010583164570482084104 * y 0 1 0 2 0 + 144906010583164570482084104 * y 0 2 0 1 0 + 410520156007919951283565939 * y 1 0 1 0 1) ^ 2 +
    (432/23542732436659287726130203852800805198478518520520953660611162896547404077908346479725157085156348479657821 : ℝ) * (39024703888483913963227143047851560218527377052330399 * y 0 1 0 2 0 - 34460757548088409814555975281854877886806794503593957 * y 0 2 0 1 0) ^ 2 +
    (240164300450795677329901343508790892528481949331788416/39024703888483913963227143047851560218527377052330399 : ℝ) * (y 0 2 0 1 0) ^ 2 := by
    simp only [G5_00012, G5_00021, G5_00102, G5_00111, G5_00120, G5_00201, G5_00210, G5_01002, G5_01011, G5_01020, G5_01101, G5_01110, G5_01200, G5_02001, G5_02010, G5_02100, G5_10002, G5_10011, G5_10020, G5_10101, G5_10110, G5_10200, G5_11001, G5_11010, G5_11100, G5_12000, G5_20001, G5_20010, G5_20100, G5_21000]
    ring
  rw [e]; positivity

set_option maxHeartbeats 0 in
/-- Sector `Σσ = 7` of the certificate. -/
theorem sec5_7 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    0 ≤ 5 * (G5 y 0 1 2 2 2 ^ 2 + G5 y 0 2 1 2 2 ^ 2 + G5 y 0 2 2 1 2 ^ 2 + G5 y 0 2 2 2 1 ^ 2 + G5 y 1 0 2 2 2 ^ 2 + G5 y 1 1 1 2 2 ^ 2 + G5 y 1 1 2 1 2 ^ 2 + G5 y 1 1 2 2 1 ^ 2 + G5 y 1 2 0 2 2 ^ 2 + G5 y 1 2 1 1 2 ^ 2 + G5 y 1 2 1 2 1 ^ 2 + G5 y 1 2 2 0 2 ^ 2 + G5 y 1 2 2 1 1 ^ 2 + G5 y 1 2 2 2 0 ^ 2 + G5 y 2 0 1 2 2 ^ 2 + G5 y 2 0 2 1 2 ^ 2 + G5 y 2 0 2 2 1 ^ 2 + G5 y 2 1 0 2 2 ^ 2 + G5 y 2 1 1 1 2 ^ 2 + G5 y 2 1 1 2 1 ^ 2 + G5 y 2 1 2 0 2 ^ 2 + G5 y 2 1 2 1 1 ^ 2 + G5 y 2 1 2 2 0 ^ 2 + G5 y 2 2 0 1 2 ^ 2 + G5 y 2 2 0 2 1 ^ 2 + G5 y 2 2 1 0 2 ^ 2 + G5 y 2 2 1 1 1 ^ 2 + G5 y 2 2 1 2 0 ^ 2 + G5 y 2 2 2 0 1 ^ 2 + G5 y 2 2 2 1 0 ^ 2) -
      12 * (y 0 1 2 2 2 * G5 y 0 1 2 2 2 + y 0 2 1 2 2 * G5 y 0 2 1 2 2 + y 0 2 2 1 2 * G5 y 0 2 2 1 2 + y 0 2 2 2 1 * G5 y 0 2 2 2 1 + y 1 0 2 2 2 * G5 y 1 0 2 2 2 + y 1 1 1 2 2 * G5 y 1 1 1 2 2 + y 1 1 2 1 2 * G5 y 1 1 2 1 2 + y 1 1 2 2 1 * G5 y 1 1 2 2 1 + y 1 2 0 2 2 * G5 y 1 2 0 2 2 + y 1 2 1 1 2 * G5 y 1 2 1 1 2 + y 1 2 1 2 1 * G5 y 1 2 1 2 1 + y 1 2 2 0 2 * G5 y 1 2 2 0 2 + y 1 2 2 1 1 * G5 y 1 2 2 1 1 + y 1 2 2 2 0 * G5 y 1 2 2 2 0 + y 2 0 1 2 2 * G5 y 2 0 1 2 2 + y 2 0 2 1 2 * G5 y 2 0 2 1 2 + y 2 0 2 2 1 * G5 y 2 0 2 2 1 + y 2 1 0 2 2 * G5 y 2 1 0 2 2 + y 2 1 1 1 2 * G5 y 2 1 1 1 2 + y 2 1 1 2 1 * G5 y 2 1 1 2 1 + y 2 1 2 0 2 * G5 y 2 1 2 0 2 + y 2 1 2 1 1 * G5 y 2 1 2 1 1 + y 2 1 2 2 0 * G5 y 2 1 2 2 0 + y 2 2 0 1 2 * G5 y 2 2 0 1 2 + y 2 2 0 2 1 * G5 y 2 2 0 2 1 + y 2 2 1 0 2 * G5 y 2 2 1 0 2 + y 2 2 1 1 1 * G5 y 2 2 1 1 1 + y 2 2 1 2 0 * G5 y 2 2 1 2 0 + y 2 2 2 0 1 * G5 y 2 2 2 0 1 + y 2 2 2 1 0 * G5 y 2 2 2 1 0) := by
  have e : 5 * (G5 y 0 1 2 2 2 ^ 2 + G5 y 0 2 1 2 2 ^ 2 + G5 y 0 2 2 1 2 ^ 2 + G5 y 0 2 2 2 1 ^ 2 + G5 y 1 0 2 2 2 ^ 2 + G5 y 1 1 1 2 2 ^ 2 + G5 y 1 1 2 1 2 ^ 2 + G5 y 1 1 2 2 1 ^ 2 + G5 y 1 2 0 2 2 ^ 2 + G5 y 1 2 1 1 2 ^ 2 + G5 y 1 2 1 2 1 ^ 2 + G5 y 1 2 2 0 2 ^ 2 + G5 y 1 2 2 1 1 ^ 2 + G5 y 1 2 2 2 0 ^ 2 + G5 y 2 0 1 2 2 ^ 2 + G5 y 2 0 2 1 2 ^ 2 + G5 y 2 0 2 2 1 ^ 2 + G5 y 2 1 0 2 2 ^ 2 + G5 y 2 1 1 1 2 ^ 2 + G5 y 2 1 1 2 1 ^ 2 + G5 y 2 1 2 0 2 ^ 2 + G5 y 2 1 2 1 1 ^ 2 + G5 y 2 1 2 2 0 ^ 2 + G5 y 2 2 0 1 2 ^ 2 + G5 y 2 2 0 2 1 ^ 2 + G5 y 2 2 1 0 2 ^ 2 + G5 y 2 2 1 1 1 ^ 2 + G5 y 2 2 1 2 0 ^ 2 + G5 y 2 2 2 0 1 ^ 2 + G5 y 2 2 2 1 0 ^ 2) -
      12 * (y 0 1 2 2 2 * G5 y 0 1 2 2 2 + y 0 2 1 2 2 * G5 y 0 2 1 2 2 + y 0 2 2 1 2 * G5 y 0 2 2 1 2 + y 0 2 2 2 1 * G5 y 0 2 2 2 1 + y 1 0 2 2 2 * G5 y 1 0 2 2 2 + y 1 1 1 2 2 * G5 y 1 1 1 2 2 + y 1 1 2 1 2 * G5 y 1 1 2 1 2 + y 1 1 2 2 1 * G5 y 1 1 2 2 1 + y 1 2 0 2 2 * G5 y 1 2 0 2 2 + y 1 2 1 1 2 * G5 y 1 2 1 1 2 + y 1 2 1 2 1 * G5 y 1 2 1 2 1 + y 1 2 2 0 2 * G5 y 1 2 2 0 2 + y 1 2 2 1 1 * G5 y 1 2 2 1 1 + y 1 2 2 2 0 * G5 y 1 2 2 2 0 + y 2 0 1 2 2 * G5 y 2 0 1 2 2 + y 2 0 2 1 2 * G5 y 2 0 2 1 2 + y 2 0 2 2 1 * G5 y 2 0 2 2 1 + y 2 1 0 2 2 * G5 y 2 1 0 2 2 + y 2 1 1 1 2 * G5 y 2 1 1 1 2 + y 2 1 1 2 1 * G5 y 2 1 1 2 1 + y 2 1 2 0 2 * G5 y 2 1 2 0 2 + y 2 1 2 1 1 * G5 y 2 1 2 1 1 + y 2 1 2 2 0 * G5 y 2 1 2 2 0 + y 2 2 0 1 2 * G5 y 2 2 0 1 2 + y 2 2 0 2 1 * G5 y 2 2 0 2 1 + y 2 2 1 0 2 * G5 y 2 2 1 0 2 + y 2 2 1 1 1 * G5 y 2 2 1 1 1 + y 2 2 1 2 0 * G5 y 2 2 1 2 0 + y 2 2 2 0 1 * G5 y 2 2 2 0 1 + y 2 2 2 1 0 * G5 y 2 2 2 1 0) =
    (1/166 : ℝ) * (498 * y 0 1 2 2 2 + 143 * y 0 2 1 2 2 + 15 * y 0 2 2 1 2 + 158 * y 1 0 2 2 2 + 20 * y 1 1 1 2 2 + 5 * y 1 2 0 2 2 + 5 * y 2 0 1 2 2) ^ 2 +
    (1/166 : ℝ) * (15 * y 2 1 2 2 0 + 5 * y 2 2 0 2 1 + 5 * y 2 2 1 0 2 + 20 * y 2 2 1 1 1 + 143 * y 2 2 1 2 0 + 158 * y 2 2 2 0 1 + 498 * y 2 2 2 1 0) ^ 2 +
    (1/1158 : ℝ) * (45 * y 0 2 1 2 2 + 399 * y 0 2 2 1 2 + 1158 * y 0 2 2 2 1 + 60 * y 1 1 2 1 2 + 306 * y 1 1 2 2 1 + 30 * y 1 2 1 2 1 + 30 * y 2 0 2 1 2 + 143 * y 2 0 2 2 1 + 10 * y 2 1 1 2 1 + 5 * y 2 2 0 2 1) ^ 2 +
    (1/1158 : ℝ) * (5 * y 1 2 0 2 2 + 10 * y 1 2 1 1 2 + 30 * y 1 2 1 2 1 + 143 * y 1 2 2 0 2 + 306 * y 1 2 2 1 1 + 1158 * y 1 2 2 2 0 + 30 * y 2 1 2 0 2 + 60 * y 2 1 2 1 1 + 399 * y 2 1 2 2 0 + 45 * y 2 2 1 2 0) ^ 2 +
    (1/6941456 : ℝ) * (-5902 * y 0 2 1 2 2 - 1185 * y 0 2 2 1 2 + 83632 * y 1 0 2 2 2 + 24648 * y 1 1 1 2 2 + 2490 * y 1 1 2 1 2 + 11474 * y 1 2 0 2 2 + 830 * y 1 2 1 1 2 + 415 * y 1 2 2 0 2 + 1265 * y 2 0 1 2 2 + 1245 * y 2 1 0 2 2) ^ 2 +
    (1/6941456 : ℝ) * (415 * y 2 0 2 2 1 + 830 * y 2 1 1 2 1 + 2490 * y 2 1 2 1 1 - 1185 * y 2 1 2 2 0 + 1245 * y 2 2 0 1 2 + 11474 * y 2 2 0 2 1 + 1265 * y 2 2 1 0 2 + 24648 * y 2 2 1 1 1 - 5902 * y 2 2 1 2 0 + 83632 * y 2 2 2 0 1) ^ 2 +
    (1/139456652712 : ℝ) * (3028818 * y 0 2 1 2 2 + 652335 * y 0 2 2 1 2 + 13340028 * y 1 1 1 2 2 + 4235526 * y 1 1 2 1 2 + 470430 * y 1 1 2 2 1 + 2348546 * y 1 2 0 2 2 + 648700 * y 1 2 1 1 2 + 89135 * y 1 2 2 0 2 + 2936589 * y 2 0 1 2 2 + 627240 * y 2 0 2 1 2 + 581025 * y 2 1 0 2 2) ^ 2 +
    (1/139456652712 : ℝ) * (470430 * y 1 2 2 1 1 + 89135 * y 2 0 2 2 1 + 648700 * y 2 1 1 2 1 + 627240 * y 2 1 2 0 2 + 4235526 * y 2 1 2 1 1 + 652335 * y 2 1 2 2 0 + 581025 * y 2 2 0 1 2 + 2348546 * y 2 2 0 2 1 + 2936589 * y 2 2 1 0 2 + 13340028 * y 2 2 1 1 1 + 3028818 * y 2 2 1 2 0) ^ 2 +
    (1/26075027051863504 : ℝ) * (420889326 * y 0 2 1 2 2 + 95026605 * y 0 2 2 1 2 - 175749066 * y 1 1 2 1 2 - 58731780 * y 1 1 2 2 1 + 78879374 * y 1 2 0 2 2 - 81885050 * y 1 2 1 1 2 - 11576635 * y 1 2 2 0 2 + 4397952603 * y 2 0 1 2 2 + 1575854432 * y 2 0 2 1 2 + 266800560 * y 2 0 2 2 1 + 2024946647 * y 2 1 0 2 2 + 355734080 * y 2 1 1 1 2 + 88933520 * y 2 1 2 0 2 + 88933520 * y 2 2 0 1 2) ^ 2 +
    (1/26075027051863504 : ℝ) * (266800560 * y 1 2 2 0 2 - 58731780 * y 1 2 2 1 1 + 88933520 * y 2 0 2 1 2 - 11576635 * y 2 0 2 2 1 + 88933520 * y 2 1 0 2 2 + 355734080 * y 2 1 1 1 2 - 81885050 * y 2 1 1 2 1 + 1575854432 * y 2 1 2 0 2 - 175749066 * y 2 1 2 1 1 + 95026605 * y 2 1 2 2 0 + 2024946647 * y 2 2 0 1 2 + 78879374 * y 2 2 0 2 1 + 4397952603 * y 2 2 1 0 2 + 420889326 * y 2 2 1 2 0) ^ 2 +
    (1/58451992201236831479144148 : ℝ) * (-8309168016435 * y 0 2 1 2 2 + 58448564945658 * y 0 2 2 1 2 + 206591628349236 * y 1 1 2 1 2 + 104250633972042 * y 1 1 2 2 1 - 4219523224941 * y 1 2 0 2 2 + 94344171043347 * y 1 2 1 1 2 + 25024350311070 * y 1 2 1 2 1 + 7657897624755 * y 1 2 2 0 2 + 52630642095022 * y 2 0 2 1 2 + 15388533186220 * y 2 0 2 2 1 - 1257609960891 * y 2 1 0 2 2 + 19069163196305 * y 2 1 1 1 2 - 146598420100 * y 2 1 1 2 1 + 169597848690 * y 2 1 2 0 2 + 2998947356620 * y 2 2 0 1 2 - 73299210050 * y 2 2 0 2 1) ^ 2 +
    (1/715034121821231152607811221454 : ℝ) * (10920864585101874 * y 0 2 1 2 2 + 20766595264329609 * y 0 2 2 1 2 - 5222162613293790 * y 1 1 2 2 1 - 190993950828379 * y 1 2 0 2 2 - 2304631072710467 * y 1 2 1 1 2 - 1217501988064860 * y 1 2 1 2 1 - 274125022897705 * y 1 2 2 0 2 + 1424058543946876 * y 2 0 2 1 2 - 1226877682919039 * y 2 0 2 2 1 - 297058134341199 * y 2 1 0 2 2 - 356868640614595 * y 2 1 1 1 2 - 113591171293330 * y 2 1 1 2 1 - 16998808571340 * y 2 1 2 0 2 + 57746606810260 * y 2 2 0 1 2 - 56795585646665 * y 2 2 0 2 1) ^ 2 +
    (1/332345587919467035222715017504255804 : ℝ) * (12002891555735576517 * y 0 2 1 2 2 + 2032869253644121830 * y 1 1 2 2 1 - 678783994412357771 * y 1 2 0 2 2 + 1011998138688988199 * y 1 2 1 1 2 + 581095352838204570 * y 1 2 1 2 1 + 107410076862016345 * y 1 2 2 0 2 - 678196991421854998 * y 2 0 2 1 2 + 306303018901947338 * y 2 0 2 2 1 - 689116161158243493 * y 2 1 0 2 2 + 66984992615795425 * y 2 1 1 1 2 + 36700416006346960 * y 2 1 1 2 1 - 31891472154727230 * y 2 1 2 0 2 - 52364557742165980 * y 2 2 0 1 2 + 18350208003173480 * y 2 2 0 2 1) ^ 2 +
    (1/1174656445740162726269819121699068899578 : ℝ) * (1027576782061149537357 * y 1 1 2 2 1 + 2901238947762397686 * y 1 2 0 2 2 - 118496741730334129467 * y 1 2 1 1 2 + 364653202352859459876 * y 1 2 1 2 1 - 19026125727313179780 * y 1 2 2 0 2 + 51440963810295327930 * y 1 2 2 1 1 - 29507883106504401312 * y 2 0 2 1 2 + 206373845977339059650 * y 2 0 2 2 1 + 7875768269934839046 * y 2 1 0 2 2 - 41410156544430345780 * y 2 1 1 1 2 + 70376827722148655830 * y 2 1 1 2 1 - 35716035490822140 * y 2 1 2 0 2 - 5037030032517629520 * y 2 2 0 1 2 + 9467931955926663950 * y 2 2 0 2 1) ^ 2 +
    (1/42570969498708560429889192760155728127457322399813578035619241375706 : ℝ) * (1657533459093556399455610569428710 * y 1 2 0 2 2 + 13092246313895652526075216960500260 * y 1 2 1 1 2 + 69797037254437289504591166371027676 * y 1 2 1 2 1 + 42572981620425008972857241312451370 * y 1 2 2 0 2 + 219636198383823892275667306464331659 * y 1 2 2 1 1 + 289290419658815271459474503725080 * y 2 0 2 1 2 - 1815044489386357810933171695403650 * y 2 0 2 2 1 - 28023827220849824247876387391740 * y 2 1 0 2 2 + 506795722192795638268468914156600 * y 2 1 1 1 2 + 16386992291406988402023376806266235 * y 2 1 1 2 1 + 10371127516825924358320945663151760 * y 2 1 2 0 2 + 71417020656550449576938877048381996 * y 2 1 2 1 1 - 9191511197891730239446445397934872 * y 2 1 2 2 0 + 546901860806860576589266917905160 * y 2 2 0 1 2 - 1581479352088186511473768139054340 * y 2 2 0 2 1 - 4101394520076872612879967969374010 * y 2 2 1 2 0) ^ 2 +
    (1/1013177195033091584054301331362620032105033211954000469956218693197288221998 : ℝ) * (61933198688913873624570603982715670160 * y 1 2 0 2 2 + 341982130270290235321401536411212696073 * y 1 2 1 1 2 + 95461077888432287137605833999250816750 * y 1 2 1 2 1 + 53999215783506697126466865396139532020 * y 1 2 2 0 2 + 170064376738965483051238883460573226302 * y 2 0 2 1 2 + 59571805089714534334097830406940103580 * y 2 0 2 2 1 + 233528747173852334507536559411819262022 * y 2 1 0 2 2 + 988495523657964079809269585537797130969 * y 2 1 1 1 2 + 381684879384018630745414371456235428598 * y 2 1 1 2 1 + 187677619852889581794398264429118767172 * y 2 1 2 0 2 + 68209113242260439664394100185017839470 * y 2 1 2 1 1 + 9033053021876979523669728368050845620 * y 2 1 2 2 0 + 231681793310807053480284599689663295472 * y 2 2 0 1 2 + 60748206279448908954746503408287592460 * y 2 2 0 2 1 - 5835400041130496452096890435973947840 * y 2 2 1 2 0) ^ 2 +
    (1/6210438657856003369466107745621876143612735348486532886993244193663639729775137484 : ℝ) * (-71495952824870844520420715275538886932595 * y 1 2 0 2 2 - 109762164690077612188163936128443582357666 * y 1 2 1 1 2 + 752846204881390044832626729086831104866333 * y 1 2 1 2 1 - 103165832224290085213988764507263583349115 * y 1 2 2 0 2 - 5803181759410509731308865342165147113524 * y 2 0 2 1 2 + 563343707258704953096500304372517979175127 * y 2 0 2 2 1 - 172387177259636090024278044322549504553934 * y 2 1 0 2 2 + 2094239346299396635811019053386449411171812 * y 2 1 1 2 1 - 37542446016462758666850608332320189139434 * y 2 1 2 0 2 + 831112253434685647880401610465376596221593 * y 2 1 2 1 1 + 81672093978522255784031585958748479164085 * y 2 1 2 2 0 - 70157809824325458539007485533576196897259 * y 2 2 0 1 2 + 566565659582747714765332331449422317929897 * y 2 2 0 2 1 - 24567241166911065466218273867384846885600 * y 2 2 1 2 0) ^ 2 +
    (1/2887750711482977445695489608506003814846719288956806033402665256156936099048662650613692 : ℝ) * (-2045782522647642443323935621471241320403765 * y 1 2 0 2 2 - 4658327668979097439977104800998217874645630 * y 1 2 1 1 2 - 12604159027756473362837061293881114401069951 * y 1 2 1 2 1 - 21313311538153672797860017362335055620775733 * y 1 2 2 0 2 - 3563450878361673019265857737597218178450120 * y 2 0 2 1 2 - 18084429874199520755077606095180708687111585 * y 2 0 2 2 1 + 10167170703034741300492636643479566128385810 * y 2 1 0 2 2 + 199048865053149604327652311309106641409030746 * y 2 1 2 0 2 + 440756316589022124776811007717236586360191281 * y 2 1 2 1 1 + 1378901946707164407242542325462850998556429991 * y 2 1 2 2 0 - 22847734765523260417068991562504970682372755 * y 2 2 0 1 2 - 37905976831612642548705965715996769458253035 * y 2 2 0 2 1 + 645765845280111986535727667403634937480489238 * y 2 2 1 2 0) ^ 2 +
    (3/1494860827634763678082517292341230171716496706675790291374913469032306921989408187729994017728 : ℝ) * (-13916759015998895576448729944395524700547641190 * y 1 2 0 2 2 - 49979936854335902495612072371445724194093100052 * y 1 2 1 1 2 - 12732760255448437348166321928673665521526334963 * y 1 2 1 2 1 - 32490772719256518891273787309874890715796497730 * y 1 2 2 0 2 + 53946602613498379429648177189169147006020384214 * y 2 0 2 1 2 + 20598965895681051603638040727362219927499461728 * y 2 0 2 2 1 - 45105238568380433753173234758638178903436018978 * y 2 1 0 2 2 - 93954725491084838785606455852472117392435170672 * y 2 1 2 0 2 - 7430923662512625165502790078067755728334278611 * y 2 1 2 1 1 + 542047544136300108459514916756496436165313967904 * y 2 2 0 1 2 + 274229525688748803243967791734731607739388579336 * y 2 2 0 2 1 - 21168320346885813783331749952392897240601307952 * y 2 2 1 2 0) ^ 2 +
    (1/18916366554341498875144996360003624008685971859981466053734156444951629630492896352397277476958912 : ℝ) * (51842043232058221522832077727903750737020927859286 * y 1 2 0 2 2 - 3414388702852783817200502414990823418157802215180 * y 1 2 1 1 2 - 609874236790723408841425960270679222294031793989 * y 1 2 1 2 1 + 2131400916808711951489452324016549761334898005010 * y 1 2 2 0 2 - 17028051255055479734441372665929232982072482591014 * y 2 0 2 1 2 - 3211380366296325000271345257507375517953766730016 * y 2 0 2 2 1 + 104693952176185304491972136544896466828357738542034 * y 2 1 0 2 2 + 8519273782766448889124969476464242014626368199120 * y 2 1 2 0 2 + 2849376523135679894073399745215723357173780249115 * y 2 1 2 1 1 + 4762934047162554456921264854014558439117790232920 * y 2 2 0 2 1 - 897073012609671890831267198404188595555603899888 * y 2 2 1 2 0) ^ 2 +
    (1/170126188375867283151886973106507995809450657564027433206402243402822113916747604478989659654789839512 : ℝ) * (3624902504396286351937822892157457410458861128184432 * y 1 2 0 2 2 + 9749914957240433176112051112269044197354052005891208 * y 1 2 1 1 2 + 5019267171005962031953041757097658090761619066507381 * y 1 2 1 2 1 + 3013842424217114624999505714558502681150847008623284 * y 1 2 2 0 2 - 1299971233742034426119215977713010992077757018993760 * y 2 0 2 1 2 - 282744079535859396886104592180621668350958954316344 * y 2 0 2 2 1 - 261397691326670266550480348864262168989799635714238 * y 2 1 2 0 2 - 529327522666590100988913955148425827327964225559895 * y 2 1 2 1 1 + 333875322915456564522696505273281953236671902005560 * y 2 2 0 2 1 + 20323165550390745172356394408626639401827721187054 * y 2 2 1 2 0) ^ 2 +
    (3/8183866572050233974583058348079067112278918799358018294916883843261048037688155515360527237972660577848 : ℝ) * (149423063615681929536779507399165746921380272994600 * y 1 2 0 2 2 + 830729295405592120644180879146053835955215987904805 * y 1 2 1 2 1 - 211414776036048357933729923481906457970460132797768 * y 1 2 2 0 2 + 153622403983230692425178824189349050504569103790876 * y 2 0 2 1 2 + 448897752985617888279854051062187140627492180793620 * y 2 0 2 2 1 - 4361277135598687255710173148251565115599196325450270 * y 2 1 2 0 2 - 9091179162442839607099141557717344649721770502656303 * y 2 1 2 1 1 - 315773663866524068686852672566530030887499947835620 * y 2 2 0 2 1 + 35253886575785608979315153092643170505512922483800902 * y 2 2 1 2 0) ^ 2 +
    (3/28074544272576294946373102169292428128105543663645351607759589793309219676511794972280319723538703717082632 : ℝ) * (83949581287630347911591995186629149371805705242867915 * y 1 2 0 2 2 - 362674656485405206031791157217776309423524978098515565 * y 1 2 1 2 1 + 71325913182759695122865408386508689485516580943315268 * y 1 2 2 0 2 + 945146561655947400155573024094272448887006260478881459 * y 2 0 2 1 2 + 2047765290137525818268013430897967096884152225957100584 * y 2 0 2 2 1 - 4462725191744784031745184430303285998515048479451563 * y 2 1 2 0 2 - 206203979249712357464572538336374758498231664562206281 * y 2 1 2 1 1 + 220644476278006063698982040722509953571683168062474349 * y 2 2 0 2 1) ^ 2 +
    (1/159061934856166437395859846125770570157099495405272377928401310393270383004787516892648929794814256609889000 : ℝ) * (724716584844085249334742106473791081517046335716374207 * y 1 2 0 2 2 - 1726519669118927900385808420643873050576736332722335493 * y 1 2 1 2 1 + 8388993136665712354753392008664127229345179066703455500 * y 1 2 2 0 2 + 86815122220577969011569458352740076597253720039777255 * y 2 0 2 1 2 + 3923051125054991632929565138778897691876031354817320865 * y 2 1 2 0 2 + 110562924483336843348949622261267471122274427031384191 * y 2 1 2 1 1 + 313373105244935213661236690474795905286978690948600441 * y 2 2 0 2 1) ^ 2 +
    (2/32696060403327019392387480024567774628608800251721728284797960815371300679401212406709313537475727754703625 : ℝ) * (50340051681591157391636055225238532399298022398804011 * y 1 2 0 2 2 - 792309163756122511401057370145174710468961337532808214 * y 1 2 1 2 1 + 68534926501401122483637112963128824074043820340673615 * y 2 0 2 1 2 + 710535945857197317938795552871402014211822399115179895 * y 2 1 2 0 2 + 2525576883446695531075834974810086841930468006155356518 * y 2 1 2 1 1 - 507369155475572305262828342314533568559875288072541357 * y 2 2 0 2 1) ^ 2 +
    (6/914541914631837244778968759550928204146253292106276471522463038824699610235269101227147890405657600124695015 : ℝ) * (6518017555223837979922272611530415721401729611621793765 * y 1 2 0 2 2 - 1411830303859355409480497031927635752906160819202379620 * y 1 2 1 2 1 + 1025186843756829196814193006642909957828283846174246325 * y 2 0 2 1 2 - 533380462102702601731837820010321300377645261390329667 * y 2 1 2 0 2 - 268887188389179056858795495600926534454864134971138131 * y 2 2 0 2 1) ^ 2 +
    (288/41046633002914546708721544054873116573103284444561802887049187188317357236666706168933308067533527854122284395 : ℝ) * (-1422737986503554888255734593810588202300615844017524990 * y 1 2 1 2 1 - 475276108488397519743614770224073729013502934819282660 * y 2 0 2 1 2 + 970882145043549431332064114002041669373407802292667651 * y 2 1 2 0 2 + 6297410624495463948745597106233280901109068650121718543 * y 2 2 0 2 1) ^ 2 +
    (1728/1759193989739939612110273233490153916265199318021514957 : ℝ) * (410520156007919951283565939 * y 1 2 1 2 1 + 144906010583164570482084104 * y 2 0 2 1 2 + 144906010583164570482084104 * y 2 1 2 0 2) ^ 2 +
    (432/23542732436659287726130203852800805198478518520520953660611162896547404077908346479725157085156348479657821 : ℝ) * (39024703888483913963227143047851560218527377052330399 * y 2 0 2 1 2 - 34460757548088409814555975281854877886806794503593957 * y 2 1 2 0 2) ^ 2 +
    (240164300450795677329901343508790892528481949331788416/39024703888483913963227143047851560218527377052330399 : ℝ) * (y 2 1 2 0 2) ^ 2 := by
    simp only [G5_01222, G5_02122, G5_02212, G5_02221, G5_10222, G5_11122, G5_11212, G5_11221, G5_12022, G5_12112, G5_12121, G5_12202, G5_12211, G5_12220, G5_20122, G5_20212, G5_20221, G5_21022, G5_21112, G5_21121, G5_21202, G5_21211, G5_21220, G5_22012, G5_22021, G5_22102, G5_22111, G5_22120, G5_22201, G5_22210]
    ring
  rw [e]; positivity

set_option maxHeartbeats 0 in
/-- Sector `Σσ = 8` of the certificate. -/
theorem sec5_8 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    0 ≤ 5 * (G5 y 0 2 2 2 2 ^ 2 + G5 y 1 1 2 2 2 ^ 2 + G5 y 1 2 1 2 2 ^ 2 + G5 y 1 2 2 1 2 ^ 2 + G5 y 1 2 2 2 1 ^ 2 + G5 y 2 0 2 2 2 ^ 2 + G5 y 2 1 1 2 2 ^ 2 + G5 y 2 1 2 1 2 ^ 2 + G5 y 2 1 2 2 1 ^ 2 + G5 y 2 2 0 2 2 ^ 2 + G5 y 2 2 1 1 2 ^ 2 + G5 y 2 2 1 2 1 ^ 2 + G5 y 2 2 2 0 2 ^ 2 + G5 y 2 2 2 1 1 ^ 2 + G5 y 2 2 2 2 0 ^ 2) -
      12 * (y 0 2 2 2 2 * G5 y 0 2 2 2 2 + y 1 1 2 2 2 * G5 y 1 1 2 2 2 + y 1 2 1 2 2 * G5 y 1 2 1 2 2 + y 1 2 2 1 2 * G5 y 1 2 2 1 2 + y 1 2 2 2 1 * G5 y 1 2 2 2 1 + y 2 0 2 2 2 * G5 y 2 0 2 2 2 + y 2 1 1 2 2 * G5 y 2 1 1 2 2 + y 2 1 2 1 2 * G5 y 2 1 2 1 2 + y 2 1 2 2 1 * G5 y 2 1 2 2 1 + y 2 2 0 2 2 * G5 y 2 2 0 2 2 + y 2 2 1 1 2 * G5 y 2 2 1 1 2 + y 2 2 1 2 1 * G5 y 2 2 1 2 1 + y 2 2 2 0 2 * G5 y 2 2 2 0 2 + y 2 2 2 1 1 * G5 y 2 2 2 1 1 + y 2 2 2 2 0 * G5 y 2 2 2 2 0) := by
  have e : 5 * (G5 y 0 2 2 2 2 ^ 2 + G5 y 1 1 2 2 2 ^ 2 + G5 y 1 2 1 2 2 ^ 2 + G5 y 1 2 2 1 2 ^ 2 + G5 y 1 2 2 2 1 ^ 2 + G5 y 2 0 2 2 2 ^ 2 + G5 y 2 1 1 2 2 ^ 2 + G5 y 2 1 2 1 2 ^ 2 + G5 y 2 1 2 2 1 ^ 2 + G5 y 2 2 0 2 2 ^ 2 + G5 y 2 2 1 1 2 ^ 2 + G5 y 2 2 1 2 1 ^ 2 + G5 y 2 2 2 0 2 ^ 2 + G5 y 2 2 2 1 1 ^ 2 + G5 y 2 2 2 2 0 ^ 2) -
      12 * (y 0 2 2 2 2 * G5 y 0 2 2 2 2 + y 1 1 2 2 2 * G5 y 1 1 2 2 2 + y 1 2 1 2 2 * G5 y 1 2 1 2 2 + y 1 2 2 1 2 * G5 y 1 2 2 1 2 + y 1 2 2 2 1 * G5 y 1 2 2 2 1 + y 2 0 2 2 2 * G5 y 2 0 2 2 2 + y 2 1 1 2 2 * G5 y 2 1 1 2 2 + y 2 1 2 1 2 * G5 y 2 1 2 1 2 + y 2 1 2 2 1 * G5 y 2 1 2 2 1 + y 2 2 0 2 2 * G5 y 2 2 0 2 2 + y 2 2 1 1 2 * G5 y 2 2 1 1 2 + y 2 2 1 2 1 * G5 y 2 2 1 2 1 + y 2 2 2 0 2 * G5 y 2 2 2 0 2 + y 2 2 2 1 1 * G5 y 2 2 2 1 1 + y 2 2 2 2 0 * G5 y 2 2 2 2 0) =
    (1/1602 : ℝ) * (1602 * y 0 2 2 2 2 + 366 * y 1 1 2 2 2 + 30 * y 1 2 1 2 2 + 173 * y 2 0 2 2 2 + 10 * y 2 1 1 2 2 + 5 * y 2 2 0 2 2) ^ 2 +
    (1/1602 : ℝ) * (5 * y 2 2 0 2 2 + 10 * y 2 2 1 1 2 + 30 * y 2 2 1 2 1 + 173 * y 2 2 2 0 2 + 366 * y 2 2 2 1 1 + 1602 * y 2 2 2 2 0) ^ 2 +
    (1/112521276 : ℝ) * (421428 * y 1 1 2 2 2 + 124728 * y 1 2 1 2 2 + 12015 * y 1 2 2 1 2 + 73819 * y 2 0 2 2 2 + 16745 * y 2 1 1 2 2 + 2365 * y 2 2 0 2 2) ^ 2 +
    (1/112521276 : ℝ) * (12015 * y 2 1 2 2 1 + 2365 * y 2 2 0 2 2 + 16745 * y 2 2 1 1 2 + 124728 * y 2 2 1 2 1 + 73819 * y 2 2 2 0 2 + 421428 * y 2 2 2 1 1) ^ 2 +
    (9/166 : ℝ) * (5 * y 1 2 1 2 2 + 51 * y 1 2 2 1 2 + 166 * y 1 2 2 2 1 + 10 * y 2 1 2 1 2 + 51 * y 2 1 2 2 1 + 5 * y 2 2 1 2 1) ^ 2 +
    (1/3548986927089954 : ℝ) * (1826313903 * y 1 2 1 2 2 + 751758957 * y 1 2 2 1 2 - 48711206 * y 2 0 2 2 2 + 797221142 * y 2 1 1 2 2 + 169624770 * y 2 1 2 1 2 - 26866035 * y 2 1 2 2 1 + 53021230 * y 2 2 0 2 2 - 2633925 * y 2 2 1 2 1) ^ 2 +
    (1/15685950376124 : ℝ) * (702380 * y 2 0 2 2 2 + 1404760 * y 2 1 1 2 2 + 4214280 * y 2 1 2 1 2 - 1107285 * y 2 1 2 2 1 + 20496643 * y 2 2 0 2 2 + 38481241 * y 2 2 1 1 2 - 3521292 * y 2 2 1 2 1 + 111662849 * y 2 2 2 0 2) ^ 2 +
    (9/6212364067568298994 : ℝ) * (1116628490 * y 1 2 2 1 2 + 205382730 * y 2 0 2 2 2 + 1527393950 * y 2 1 1 2 2 + 9272021508 * y 2 1 2 1 2 + 2256294185 * y 2 1 2 2 1 + 5839566578 * y 2 2 0 2 2 + 27817506553 * y 2 2 1 1 2 + 10394315284 * y 2 2 1 2 1) ^ 2 +
    (1/4739201205874749898355385006941516557369188 : ℝ) * (-5630997013802935575777 * y 1 2 2 1 2 + 19261938551990382281323 * y 2 0 2 2 2 + 69963702832498796796749 * y 2 1 1 2 2 + 22015006926036371921688 * y 2 1 2 1 2 + 3125533432418301316500 * y 2 1 2 2 1 + 17540706273577090511437 * y 2 2 0 2 2 - 1496551339293138554340 * y 2 2 1 2 1) ^ 2 +
    (3/168236733940278002024093477587744107714327437528 : ℝ) * (-351866985893305049597544 * y 1 2 2 1 2 - 106452732569501908953740 * y 2 0 2 2 2 + 2317384599535361691434239 * y 2 1 2 1 2 + 7213886363750195608885416 * y 2 1 2 2 1 - 225909368879095228867360 * y 2 2 0 2 2 + 2748783345617907216549719 * y 2 2 1 2 1) ^ 2 +
    (9/7707183106329085464309351220786414806543952669454 : ℝ) * (25641157238265491038555906 * y 1 2 2 1 2 + 812302281945843678895845 * y 2 0 2 2 2 + 11058545325080040915438492 * y 2 1 2 1 2 - 50307412952405731697377 * y 2 2 0 2 2 - 488040965581957945048304 * y 2 2 1 2 1) ^ 2 +
    (48/2462281751225809700932085799512287803939008444687995 : ℝ) * (19313033600713817283080461 * y 2 0 2 2 2 - 26169538902587605575205292 * y 2 1 2 1 2 + 192056990902987184118737915 * y 2 2 0 2 2 - 10530523242186516130597096 * y 2 2 1 2 1) ^ 2 +
    (27/78912526669363770234061931459323653336804555301997480 : ℝ) * (1438082738067502326480688292 * y 2 0 2 2 2 - 114492224223970192426234229 * y 2 1 2 1 2 + 25926335416281444092516803 * y 2 2 1 2 1) ^ 2 +
    (32419493995347954/125935663733572780498135929463405421266621 : ℝ) * (-12106288724941 * y 2 1 2 1 2 + 50041096047011 * y 2 2 1 2 1) ^ 2 +
    (11028693524250816/50041096047011 : ℝ) * (y 2 1 2 1 2) ^ 2 := by
    simp only [G5_02222, G5_11222, G5_12122, G5_12212, G5_12221, G5_20222, G5_21122, G5_21212, G5_21221, G5_22022, G5_22112, G5_22121, G5_22202, G5_22211, G5_22220]
    ring
  rw [e]; positivity

set_option maxHeartbeats 0 in
/-- Sector `Σσ = 9` of the certificate. -/
theorem sec5_9 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    0 ≤ 5 * (G5 y 1 2 2 2 2 ^ 2 + G5 y 2 1 2 2 2 ^ 2 + G5 y 2 2 1 2 2 ^ 2 + G5 y 2 2 2 1 2 ^ 2 + G5 y 2 2 2 2 1 ^ 2) -
      12 * (y 1 2 2 2 2 * G5 y 1 2 2 2 2 + y 2 1 2 2 2 * G5 y 2 1 2 2 2 + y 2 2 1 2 2 * G5 y 2 2 1 2 2 + y 2 2 2 1 2 * G5 y 2 2 2 1 2 + y 2 2 2 2 1 * G5 y 2 2 2 2 1) := by
  have e : 5 * (G5 y 1 2 2 2 2 ^ 2 + G5 y 2 1 2 2 2 ^ 2 + G5 y 2 2 1 2 2 ^ 2 + G5 y 2 2 2 1 2 ^ 2 + G5 y 2 2 2 2 1 ^ 2) -
      12 * (y 1 2 2 2 2 * G5 y 1 2 2 2 2 + y 2 1 2 2 2 * G5 y 2 1 2 2 2 + y 2 2 1 2 2 * G5 y 2 2 1 2 2 + y 2 2 2 1 2 * G5 y 2 2 2 1 2 + y 2 2 2 2 1 * G5 y 2 2 2 2 1) =
    (3/74 : ℝ) * (222 * y 1 2 2 2 2 + 61 * y 2 1 2 2 2 + 5 * y 2 2 1 2 2) ^ 2 +
    (3/74 : ℝ) * (5 * y 2 2 1 2 2 + 61 * y 2 2 2 1 2 + 222 * y 2 2 2 2 1) ^ 2 +
    (3/2723348 : ℝ) * (12127 * y 2 1 2 2 2 + 36802 * y 2 2 1 2 2 + 12127 * y 2 2 2 1 2) ^ 2 +
    (3/2920036180139684 : ℝ) * (1072222933 * y 2 1 2 2 2 - 106213909 * y 2 2 2 1 2) ^ 2 +
    (1254023309088/1072222933 : ℝ) * (y 2 2 2 1 2) ^ 2 := by
    simp only [G5_12222, G5_21222, G5_22122, G5_22212, G5_22221]
    ring
  rw [e]; positivity

set_option maxHeartbeats 0 in
/-- Sector `Σσ = 10` of the certificate. -/
theorem sec5_10 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    0 ≤ 5 * (G5 y 2 2 2 2 2 ^ 2) -
      12 * (y 2 2 2 2 2 * G5 y 2 2 2 2 2) := by
  have e : 5 * (G5 y 2 2 2 2 2 ^ 2) -
      12 * (y 2 2 2 2 2 * G5 y 2 2 2 2 2) =
    (2592 : ℝ) * (y 2 2 2 2 2) ^ 2 := by
    simp only [G5_22222]
    ring
  rw [e]; positivity

end APEX.AKLT.Gap
