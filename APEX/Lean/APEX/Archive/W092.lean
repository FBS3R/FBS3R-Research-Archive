import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
`hopf_triad_bounce_target` is the audit's lean target verbatim (stated with `deriv`).
## Converse and uniqueness (`bounce_converse_unique`)
Let `A > 0` be any `C²` solution of the second-order equation `Ä = h²A − D/A³` on `ℝ` (`h, D > 0`)
which satisfies the first Friedmann constraint `Ȧ² = h²A² − C + D/A²` at a single time `t₀`,
with `Ȧ(t₀) = 0` (a turning point) and `Ä(t₀) > 0` (nondegenerate bounce). Then necessarily
`C > 0` and `4h²D < C²` (condition (9); with `C = 1 − η` this gives `η < 1`), and `A` coincides
everywhere with the closed form (10): the bounce of Prop. 1 is the unique nondegenerate bounce.
(`η > 0` is not forced by the equations: it is a sign assumption on the source, not a
consequence.) Ingredients: `energy_conserved` (the constraint propagates), `ode_zero`
(`ġ = kg`, `g(t₀) = 0 ⇒ g ≡ 0`), and `x = A²` solving `ẍ = 4h²x − 2C`.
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

namespace APEX.Archive.W092

open Real

/-- `ġ = k g`, `g t₀ = 0` forces `g ≡ 0`. -/
theorem ode_zero (g g' : ℝ → ℝ) (k t₀ : ℝ) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hgk : ∀ t, g' t = k * g t) (h0 : g t₀ = 0) : ∀ t, g t = 0 := by
  have hφ : ∀ t, HasDerivAt (fun s => g s * Real.exp (-k * s)) 0 t := by
    intro t
    have he : HasDerivAt (fun s => Real.exp (-k * s)) (Real.exp (-k * t) * (-k * 1)) t :=
      ((hasDerivAt_id t).const_mul (-k)).exp
    have := (hg t).mul he
    convert this using 1
    rw [hgk t]; ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hφ t).differentiableAt)
    (fun t => (hφ t).deriv)
  intro t
  have := hc t t₀
  simp only [h0, zero_mul] at this
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd h (Real.exp_pos _).ne'

/-- The first Friedmann equation is a first integral of the second one. -/
theorem energy_conserved (h D : ℝ) (A A' : ℝ → ℝ) (hA : ∀ t, HasDerivAt A (A' t) t)
    (hA' : ∀ t, HasDerivAt A' (h ^ 2 * A t - D / A t ^ 3) t) (hpos : ∀ t, 0 < A t) (s t : ℝ) :
    A' t ^ 2 - h ^ 2 * A t ^ 2 - D / A t ^ 2 = A' s ^ 2 - h ^ 2 * A s ^ 2 - D / A s ^ 2 := by
  have hE : ∀ t, HasDerivAt (fun t => A' t ^ 2 - h ^ 2 * A t ^ 2 - D / A t ^ 2) 0 t := by
    intro t
    have ha := (hpos t).ne'
    have h1 := (hA' t).pow 2
    have h2 := ((hA t).pow 2).const_mul (h ^ 2)
    have h3 := (hasDerivAt_const t D).div ((hA t).pow 2) (pow_ne_zero 2 ha)
    have := (h1.sub h2).sub h3
    convert this using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hE t).differentiableAt) (fun t => (hE t).deriv) t s

/-- **W092 Prop. 1, converse and uniqueness.** -/
theorem bounce_converse_unique (h C D t₀ : ℝ) (hh : 0 < h) (hD : 0 < D) (A A' : ℝ → ℝ)
    (hA : ∀ t, HasDerivAt A (A' t) t) (hA' : ∀ t, HasDerivAt A' (h ^ 2 * A t - D / A t ^ 3) t)
    (hpos : ∀ t, 0 < A t)
    (hF1 : A' t₀ ^ 2 = h ^ 2 * A t₀ ^ 2 - C + D / A t₀ ^ 2)
    (hturn : A' t₀ = 0) (hnondeg : 0 < h ^ 2 * A t₀ - D / A t₀ ^ 3) :
    0 < C ∧ 4 * h ^ 2 * D < C ^ 2 ∧ ∀ t, A t = a h C D t₀ t := by
  have hA0 := hpos t₀
  set x0 := A t₀ ^ 2 with hx0
  have hx0pos : 0 < x0 := by positivity
  -- the quadratic constraint at `t₀`
  have hq : h ^ 2 * x0 ^ 2 - C * x0 + D = 0 := by
    rw [hturn] at hF1
    rw [hx0]
    field_simp at hF1
    linear_combination -hF1
  have hnd : D < h ^ 2 * x0 ^ 2 := by
    rw [hx0]
    have : 0 < h ^ 2 * A t₀ ^ 4 - D := by
      have h4 : (0 : ℝ) < A t₀ ^ 3 := by positivity
      have := mul_pos hnondeg h4
      field_simp at this
      linarith
    nlinarith
  have hC : C = (h ^ 2 * x0 ^ 2 + D) / x0 := by
    field_simp; linarith
  have hCpos : 0 < C := by rw [hC]; positivity
  set Sv := (h ^ 2 * x0 ^ 2 - D) / x0 with hSv
  have hSvpos : 0 < Sv := div_pos (by linarith) hx0pos
  have hdisc_eq : C ^ 2 - 4 * h ^ 2 * D = Sv ^ 2 := by
    rw [hC, hSv]; field_simp; ring
  have hdisc : 4 * h ^ 2 * D < C ^ 2 := by nlinarith
  have hS : S h C D = Sv := by
    unfold S; rw [hdisc_eq]; exact Real.sqrt_sq hSvpos.le
  refine ⟨hCpos, hdisc, ?_⟩
  -- `X = A²` and the closed form `x` both solve `ẍ = 4h²x − 2C` with the same data at `t₀`
  have hE : ∀ t, A' t ^ 2 = h ^ 2 * A t ^ 2 - C + D / A t ^ 2 := by
    intro t
    have := energy_conserved h D A A' hA hA' hpos t t₀
    rw [hF1] at this; linarith
  set y : ℝ → ℝ := fun t => A t ^ 2 - x h C D t₀ t with hy
  set y' : ℝ → ℝ := fun t => 2 * A t * A' t - x' h C D t₀ t with hy'
  have hdy : ∀ t, HasDerivAt y (y' t) t := by
    intro t
    have := ((hA t).pow 2).sub (hasDerivAt_x (C := C) (D := D) (t₀ := t₀) hh t)
    convert this using 1
    simp only [hy']; push_cast; ring
  have hcosh : ∀ t, 2 * S h C D * cosh (2 * h * (t - t₀)) = 4 * h ^ 2 * x h C D t₀ t - 2 * C := by
    intro t; unfold x; field_simp; ring
  have hdy' : ∀ t, HasDerivAt y' (4 * h ^ 2 * y t) t := by
    intro t
    have ha := (hpos t).ne'
    have h1 := (((hA t).const_mul 2).mul (hA' t)).sub
      (hasDerivAt_x' (C := C) (D := D) (t₀ := t₀) hh t)
    convert h1 using 1
    rw [hcosh t]
    simp only [hy]
    have k1 : A t * (D / A t ^ 3) = D / A t ^ 2 := by field_simp
    linear_combination (-2) * hE t + 2 * k1
  set w : ℝ → ℝ := fun t => y' t + 2 * h * y t with hw
  have hdw : ∀ t, HasDerivAt w (4 * h ^ 2 * y t + 2 * h * y' t) t := fun t =>
    (hdy' t).add ((hdy t).const_mul (2 * h))
  have hy0 : y t₀ = 0 := by
    simp only [hy, x, sub_self, mul_zero, Real.cosh_zero, mul_one, hS]
    rw [hC, hSv]; field_simp; ring
  have hy'0 : y' t₀ = 0 := by
    simp only [hy', hturn, x', sub_self, mul_zero, Real.sinh_zero, zero_div]
  have hw0 : ∀ t, w t = 0 := ode_zero w _ (2 * h) t₀ hdw (fun t => by simp only [hw]; ring)
    (by simp only [hw, hy0, hy'0]; ring)
  have hy_zero : ∀ t, y t = 0 := ode_zero y y' (-2 * h) t₀ hdy
    (fun t => by have := hw0 t; simp only [hw] at this; linarith) hy0
  intro t
  have h1 := hy_zero t
  simp only [hy] at h1
  unfold a
  rw [← sub_eq_zero.mp h1]
  exact (Real.sqrt_sq (hpos t).le).symm

/-- The audit's lean target verbatim (with `deriv`). -/
theorem hopf_triad_bounce_target (h C D t₀ : ℝ) (hh : 0 < h) (hD : 0 < D)
    (hdisc : 4 * h ^ 2 * D < C ^ 2) (hC : 0 < C) :
    let a := fun t => Real.sqrt ((C + Real.sqrt (C ^ 2 - 4 * h ^ 2 * D) *
      Real.cosh (2 * h * (t - t₀))) / (2 * h ^ 2))
    (∀ t, 0 < a t) ∧ (∀ t, (deriv a t) ^ 2 = h ^ 2 * (a t) ^ 2 - C + D / (a t) ^ 2) ∧
    (∀ t, deriv (deriv a) t = h ^ 2 * a t - D / (a t) ^ 3) ∧ (∀ t, a (2 * t₀ - t) = a t) := by
  intro a'
  have ha : a' = a h C D t₀ := rfl
  have hd : deriv a' = APEX.Archive.W092.a' h C D t₀ := by
    funext t; rw [ha]; exact (hasDerivAt_a hh hC t).deriv
  obtain ⟨p1, -, -, p4, p5, p6, -⟩ := hopf_triad_bounce (t₀ := t₀) hh hD hC hdisc
  refine ⟨by rw [ha]; exact p1, fun t => by rw [hd, ha]; exact p4 t,
    fun t => by rw [hd, ha]; exact (p5 t).deriv, fun t => by rw [ha]; exact p6 t⟩

end APEX.Archive.W092

