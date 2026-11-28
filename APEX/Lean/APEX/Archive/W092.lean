import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# FBS3R-W092 (2026-10-15, *Exact closed cosmological backgrounds sourced by an isotropic Hopf
triad*)

Audit claim `FBS3R-W092#1` (status OPEN). Original audit text:
«Точный несингулярный замкнутый отскок для ограниченной области констант.»
Paper, Prop. 1: with `h² = Λ/3`, `η = 32πGκ`, `D = 64πGλ`, `C = 1 − η`, the Einstein equations are
`ȧ² = h²a² − C + D/a²`, `ä = h²a − D/a³` (eq. 8); if `0 < η < 1`, `0 < 4h²D < C²` (eq. 9) there is a
regular time-symmetric bouncing solution
`a(t)² = (C + √(C² − 4h²D) cosh(2h(t − t₀)))/(2h²)` (eq. 10).

## Proved (`hopf_triad_bounce`)
For `h > 0`, `D > 0`, `C > 0`, `4h²D < C²` (this is eq. (9): `0 < η < 1` gives `C > 0`), the
function `a` of eq. (10) is strictly positive for all `t ∈ ℝ`, differentiable twice with explicit
derivatives `a'`, `a''`, satisfies **both** equations (8) for all `t`, is symmetric about `t₀`,
has `a'(t₀) = 0` and attains its global minimum at `t₀` (nonsingular bounce).
`hopf_triad_bounce_eta` restates it in the paper's variables `η`.
The converse direction of Prop. 1 is not formalised.
-/

namespace APEX.Archive.W092

open Real

variable (h C D t₀ : ℝ)

noncomputable def S : ℝ := √(C ^ 2 - 4 * h ^ 2 * D)
noncomputable def x (t : ℝ) : ℝ := (C + S h C D * cosh (2 * h * (t - t₀))) / (2 * h ^ 2)
noncomputable def x' (t : ℝ) : ℝ := S h C D * sinh (2 * h * (t - t₀)) / h
/-- The scale factor of eq. (10). -/
noncomputable def a (t : ℝ) : ℝ := √(x h C D t₀ t)
noncomputable def a' (t : ℝ) : ℝ := x' h C D t₀ t / (2 * a h C D t₀ t)

variable {h C D t₀}

theorem S_sq (hdisc : 4 * h ^ 2 * D < C ^ 2) : S h C D ^ 2 = C ^ 2 - 4 * h ^ 2 * D :=
  Real.sq_sqrt (by linarith)

theorem x_pos (hh : 0 < h) (hC : 0 < C) (t : ℝ) : 0 < x h C D t₀ t := by
  unfold x
  have : 0 ≤ S h C D * cosh (2 * h * (t - t₀)) :=
    mul_nonneg (Real.sqrt_nonneg _) (le_trans zero_le_one (one_le_cosh _))
  positivity

theorem hasDerivAt_x (hh : 0 < h) (t : ℝ) : HasDerivAt (x h C D t₀) (x' h C D t₀ t) t := by
  have h1 : HasDerivAt (fun t => 2 * h * (t - t₀)) (2 * h) t := by
    simpa using ((hasDerivAt_id' t).sub_const t₀).const_mul (2 * h)
  have h2 := (h1.cosh.const_mul (S h C D)).const_add C
  have h3 := h2.div_const (2 * h ^ 2)
  unfold x x'
  convert h3 using 1
  field_simp

theorem hasDerivAt_x' (hh : 0 < h) (t : ℝ) :
    HasDerivAt (x' h C D t₀) (2 * S h C D * cosh (2 * h * (t - t₀))) t := by
  have h1 : HasDerivAt (fun t => 2 * h * (t - t₀)) (2 * h) t := by
    simpa using ((hasDerivAt_id' t).sub_const t₀).const_mul (2 * h)
  have h3 := (h1.sinh.const_mul (S h C D)).div_const h
  unfold x'
  convert h3 using 1
  field_simp

theorem x'_sq (hh : 0 < h) (hdisc : 4 * h ^ 2 * D < C ^ 2) (t : ℝ) :
    x' h C D t₀ t ^ 2 = 4 * (h ^ 2 * x h C D t₀ t ^ 2 - C * x h C D t₀ t + D) := by
  unfold x' x
  have hs := S_sq hdisc
  have hc := Real.cosh_sq (2 * h * (t - t₀))
  field_simp
  linear_combination (-4 * S h C D ^ 2) * hc - 4 * hs

theorem a_pos (hh : 0 < h) (hC : 0 < C) (t : ℝ) : 0 < a h C D t₀ t :=
  Real.sqrt_pos.2 (x_pos hh hC t)

theorem a_sq (hh : 0 < h) (hC : 0 < C) (t : ℝ) : a h C D t₀ t ^ 2 = x h C D t₀ t :=
  Real.sq_sqrt (x_pos hh hC t).le

theorem hasDerivAt_a (hh : 0 < h) (hC : 0 < C) (t : ℝ) :
    HasDerivAt (a h C D t₀) (a' h C D t₀ t) t := by
  have := (hasDerivAt_x (C := C) (D := D) (t₀ := t₀) hh t).sqrt (x_pos hh hC t).ne'
  unfold a' a
  exact this

/-- First Friedmann equation `ȧ² = h²a² − C + D/a²`. -/
theorem friedmann1 (hh : 0 < h) (hC : 0 < C) (hdisc : 4 * h ^ 2 * D < C ^ 2) (t : ℝ) :
    a' h C D t₀ t ^ 2 = h ^ 2 * a h C D t₀ t ^ 2 - C + D / a h C D t₀ t ^ 2 := by
  have ha := a_pos (D := D) (t₀ := t₀) hh hC t
  have hx := a_sq (D := D) (t₀ := t₀) hh hC t
  have hk := x'_sq (t₀ := t₀) hh hdisc t
  unfold a'
  rw [← hx] at hk
  field_simp
  linear_combination hk

/-- Second equation `ä = h²a − D/a³`. -/
theorem friedmann2 (hh : 0 < h) (hC : 0 < C) (hdisc : 4 * h ^ 2 * D < C ^ 2) (t : ℝ) :
    HasDerivAt (a' h C D t₀) (h ^ 2 * a h C D t₀ t - D / a h C D t₀ t ^ 3) t := by
  have ha := a_pos (D := D) (t₀ := t₀) hh hC t
  have hx := a_sq (D := D) (t₀ := t₀) hh hC t
  have hk := x'_sq (t₀ := t₀) hh hdisc t
  have hd := ((hasDerivAt_x' (C := C) (D := D) (t₀ := t₀) hh t).div
    ((hasDerivAt_a (D := D) (t₀ := t₀) hh hC t).const_mul 2) (by positivity))
  have hcosh : 2 * S h C D * cosh (2 * h * (t - t₀)) = 4 * h ^ 2 * x h C D t₀ t - 2 * C := by
    unfold x; field_simp; ring
  unfold a' at hd ⊢
  convert hd using 1
  rw [hcosh, ← hx]
  rw [← hx] at hk
  field_simp
  linear_combination hk

theorem a_symm (t : ℝ) : a h C D t₀ (2 * t₀ - t) = a h C D t₀ t := by
  unfold a x
  rw [show 2 * h * (2 * t₀ - t - t₀) = -(2 * h * (t - t₀)) by ring, Real.cosh_neg]

theorem a'_t₀ : a' h C D t₀ t₀ = 0 := by
  simp [a', x']

theorem a_min (hh : 0 < h) (t : ℝ) : a h C D t₀ t₀ ≤ a h C D t₀ t := by
  unfold a x
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [sub_self, mul_zero, Real.cosh_zero, mul_one]
  have := Real.sqrt_nonneg (C ^ 2 - 4 * h ^ 2 * D)
  have h1 := one_le_cosh (2 * h * (t - t₀))
  unfold S
  nlinarith

/-- **W092 Prop. 1 (existence of the nonsingular bounce).** -/
theorem hopf_triad_bounce (hh : 0 < h) (hD : 0 < D) (hC : 0 < C)
    (hdisc : 4 * h ^ 2 * D < C ^ 2) :
    (∀ t, 0 < a h C D t₀ t) ∧
    (∀ t, a h C D t₀ t ^ 2 =
      (C + √(C ^ 2 - 4 * h ^ 2 * D) * cosh (2 * h * (t - t₀))) / (2 * h ^ 2)) ∧
    (∀ t, HasDerivAt (a h C D t₀) (a' h C D t₀ t) t) ∧
    (∀ t, a' h C D t₀ t ^ 2 = h ^ 2 * a h C D t₀ t ^ 2 - C + D / a h C D t₀ t ^ 2) ∧
    (∀ t, HasDerivAt (a' h C D t₀) (h ^ 2 * a h C D t₀ t - D / a h C D t₀ t ^ 3) t) ∧
    (∀ t, a h C D t₀ (2 * t₀ - t) = a h C D t₀ t) ∧
    a' h C D t₀ t₀ = 0 ∧ (∀ t, a h C D t₀ t₀ ≤ a h C D t₀ t) := by
  have _ := hD
  exact ⟨a_pos hh hC, a_sq hh hC, hasDerivAt_a hh hC, friedmann1 hh hC hdisc,
    friedmann2 hh hC hdisc, a_symm, a'_t₀, a_min hh⟩

/-- The same in the paper's variables: `C = 1 − η`, hypotheses (9) `0 < η < 1`, `0 < 4h²D < C²`. -/
theorem hopf_triad_bounce_eta (η : ℝ) (hh : 0 < h) (hη : 0 < η ∧ η < 1) (hD : 0 < 4 * h ^ 2 * D)
    (hdisc : 4 * h ^ 2 * D < (1 - η) ^ 2) :
    (∀ t, 0 < a h (1 - η) D t₀ t) ∧
    (∀ t, a' h (1 - η) D t₀ t ^ 2 = h ^ 2 * a h (1 - η) D t₀ t ^ 2 - (1 - η) + D / a h (1 - η) D t₀ t ^ 2) ∧
    (∀ t, HasDerivAt (a' h (1 - η) D t₀) (h ^ 2 * a h (1 - η) D t₀ t - D / a h (1 - η) D t₀ t ^ 3) t) ∧
    (∀ t, HasDerivAt (a h (1 - η) D t₀) (a' h (1 - η) D t₀ t) t) := by
  have hD' : 0 < D := by
    have : 0 < 4 * h ^ 2 := by positivity
    exact pos_of_mul_pos_right hD this.le
  have hC : 0 < 1 - η := by linarith
  obtain ⟨p1, -, p3, p4, p5, -⟩ := hopf_triad_bounce (t₀ := t₀) hh hD' hC hdisc
  exact ⟨p1, p4, p5, p3⟩

end APEX.Archive.W092

