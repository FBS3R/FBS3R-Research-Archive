import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Matched-circle count for the cubic 3-torus (APEX-COS-9)

**Status: KNOWN_RESULT (Cornish–Spergel–Starkman 1998), formalized as lattice counting.**

Setting. The cubic 3-torus `E1` of side `L` is `ℝ³/(Lℤ)³`. A translate `x ↦ x + Lv` (`v ∈ ℤ³ ∖ 0`)
produces a pair of matched circles on the last-scattering sphere of radius `R` iff `L|v| < 2R`
(Euclidean case of `Cosmology/MatchedCircles.lean`: the circle has radius² `R² − L²|v|²/4`). The pair
from `v` coincides with the pair from `−v`, so

  `#(circle pairs) = #{v ∈ ℤ³ : 0 < |v|² , L²|v|² < 4R²} / 2`.

## Main results
* `no_circles`: if `L ≥ 2R` there are no matched circles (Planck's null result therefore only bounds `L`
  from below — it does not exclude the torus).
* `three_pairs`: if `L² < 4R² ≤ 2L²` the circle-producing vectors are exactly the six `±eᵢ`:
  **3 pairs of back-to-back circles**.
* `count_le_one`, `count_le_two`, `count_le_three`: the number of lattice vectors with `0 < |v|² ≤ m`
  is `6, 18, 26` for `m = 1, 2, 3`, giving `3, 9, 13` circle pairs when `L²m < 4R² ≤ L²(m+1)`.
* `pairs_formula`: the general statement for those windows.

Not formalized: identification of real CMB data with the model, the statistics of circle searches,
non-cubic tori and the other nine flat forms (twisted pairs).
-/

namespace APEX.Cosmology.TorusCircles

abbrev V := Fin 3 → ℤ

def ns (v : V) : ℤ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

/-- Lattice vectors producing circles: `0 < |v|²` and `L²|v|² < 4R²`. -/
def Produces (L R : ℝ) (v : V) : Prop := 0 < ns v ∧ L ^ 2 * (ns v : ℝ) < 4 * R ^ 2

theorem no_circles {L R : ℝ} (hR : 0 ≤ R) (hL : 2 * R ≤ L) (v : V) : ¬ Produces L R v := by
  rintro ⟨h0, h1⟩
  have h1' : (1 : ℝ) ≤ (ns v : ℝ) := by exact_mod_cast h0
  have : 4 * R ^ 2 ≤ L ^ 2 := by nlinarith
  nlinarith

/-- The box `{-1,0,1}³`. -/
def box : Finset V := Fintype.piFinset fun _ => Finset.Icc (-1 : ℤ) 1

theorem coord_small {v : V} (h : ns v ≤ 3) (i : Fin 3) : -1 ≤ v i ∧ v i ≤ 1 := by
  unfold ns at h
  have h0 := sq_nonneg (v 0); have h1 := sq_nonneg (v 1); have h2 := sq_nonneg (v 2)
  have key : v i ^ 2 ≤ 3 := by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have hlt : v i ^ 2 < 2 ^ 2 := by linarith
  have := abs_lt_of_sq_lt_sq' hlt (by norm_num)
  constructor <;> omega

theorem mem_box {v : V} (h : ns v ≤ 3) : v ∈ box := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  exact coord_small h

/-- Lattice vectors with `0 < |v|² ≤ m`. -/
def shell (m : ℤ) : Finset V := box.filter fun v => 0 < ns v ∧ ns v ≤ m

theorem mem_shell {m : ℤ} (hm : m ≤ 3) (v : V) : v ∈ shell m ↔ 0 < ns v ∧ ns v ≤ m := by
  unfold shell
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨mem_box (h.2.trans hm), h⟩

theorem count_le_one : (shell 1).card = 6 := by decide
theorem count_le_two : (shell 2).card = 18 := by decide
theorem count_le_three : (shell 3).card = 26 := by decide

/-- The six unit vectors. -/
def units : Finset V := {![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]}

theorem shell_one_eq : shell 1 = units := by decide

theorem produces_iff_shell {L R : ℝ} (hL : 0 < L) {m : ℤ} (hm : m ≤ 3)
    (hlo : L ^ 2 * m < 4 * R ^ 2) (hhi : 4 * R ^ 2 ≤ L ^ 2 * (m + 1)) (v : V) :
    Produces L R v ↔ v ∈ shell m := by
  rw [mem_shell hm]
  have hL2 : 0 < L ^ 2 := by positivity
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    by_contra hc
    push Not at hc
    have : ((m + 1 : ℤ) : ℝ) ≤ (ns v : ℝ) := by exact_mod_cast hc
    push_cast at this
    nlinarith
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    have : (ns v : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    nlinarith

/-- **Three pairs of circles** when `L < 2R ≤ √2 L`. -/
theorem three_pairs {L R : ℝ} (hL : 0 < L) (hlo : L ^ 2 < 4 * R ^ 2) (hhi : 4 * R ^ 2 ≤ 2 * L ^ 2)
    (v : V) : Produces L R v ↔ v ∈ units := by
  rw [← shell_one_eq]
  exact produces_iff_shell hL (by norm_num) (by simpa using hlo) (by norm_num; linarith) v

/-- Number of circle pairs in the first three windows: `3, 9, 13`. -/
theorem pairs_formula : (shell 1).card / 2 = 3 ∧ (shell 2).card / 2 = 9 ∧ (shell 3).card / 2 = 13 := by
  rw [count_le_one, count_le_two, count_le_three]; norm_num

end APEX.Cosmology.TorusCircles
